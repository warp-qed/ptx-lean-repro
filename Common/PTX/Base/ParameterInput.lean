import Common.PTX.Base.Codec

namespace PTX.Model

/-- Immutable HOST-PASSED input bytes of this launch, as part of its G.
This is input data, not an oracle, mutable heap, or result callback. Missing
bytes are absent; a direct parameter load must fail instead of guessing them. -/
abbrev EntryParameterImage := ByteAddress → Option SymbolicByte

namespace EntryParameters
set_option maxHeartbeats 2000000

/-- A finite host argument image; it is visible only in this launch's
entry-parameter address space. This constructs data, not load semantics. -/
def imageOfBytes (launch : LaunchId) (size : Nat) (bytes : Fin size → SymbolicByte) :
    EntryParameterImage := fun address=>
  if address.space=.kernelParam launch.device launch.grid then
    if within : address.offset.toNat<size then some (bytes ⟨address.offset.toNat,within⟩) else none
  else none

def byteBits : SymbolicByte → Option (BitVec 8)
  | .bits value=>some value
  | _=>none

def assembleLittleEndian (n : Nat) (bytes : Fin n → BitVec 8) : BitVec (8*n) :=
  (BitVec.ofBoolListLE (List.ofFn fun bit : Fin (8*n)=>
    (bytes ⟨bit.val/8,by omega⟩).getLsbD (bit.val%8))).cast (by simp)

noncomputable def decodeBits (n : Nat) (bytes : Fin n → SymbolicByte) : Option (BitVec (8*n)) := by
  classical
  exact if ∀ i,(byteBits (bytes i)).isSome then
    some (assembleLittleEndian n (fun i=>(byteBits (bytes i)).getD 0)) else none

/-- Exact-real decoding matches the existing symbolic-byte abstraction.
Mixed formats, incomplete fragments and arbitrary IEEE reinterpretations
are rejected; canonical all-zero bytes represent real zero. -/
noncomputable def decodeReal (format : FloatFormat)
    (bytes : Fin format.bytes → SymbolicByte) : Option ℝ := by
  classical
  exact if ∀ i,bytes i=.bits 0 then some 0 else
    match bytes ⟨0,format.bytes_positive⟩ with
    | .realFragment _ value _=>if ∀ i,bytes i=realBytes format value i then some value else none
    | _=>none

noncomputable def decodeHalfLanes (format : FloatFormat) (lanes : Nat)
    (bytes : Fin (lanes*format.bytes) → SymbolicByte) : Option (Fin lanes → ℝ) := by
  classical
  let lane : Fin lanes → Option ℝ:=fun i=>decodeReal format (fun j=>bytes (packedByteIndex format lanes i j))
  exact if ∀ i,(lane i).isSome then some (fun i=>(lane i).getD 0) else none

noncomputable def decodeHalfRaw (format : FloatFormat) (width : IntegerWidth)
    (bytes : Fin width.bytes → SymbolicByte) : Option Scalar := by
  classical
  let lanes:=width.bytes/format.bytes
  exact if shape : format.isHalf=true ∧ 0<lanes ∧ lanes*format.bytes=width.bytes then do
    let values←decodeHalfLanes format lanes (fun i=>bytes (i.cast shape.2.2))
    if single : width=.w16 then
      pure (.real format (values ⟨0,shape.2.1⟩))
    else pure (.packedReal format lanes values)
  else none

/-- Reconstruct an opaque raw word only from complete, matching symbolic
fragments of the supplied host bytes. No Oracle or numeric bitcast is used. -/
noncomputable def decodeRawReal (width : IntegerWidth)
    (bytes : Fin width.bytes → SymbolicByte) : Option Scalar := by
  classical
  have positive : 0<width.bytes := by cases width <;> decide
  exact match bytes ⟨0,positive⟩ with
  | .realFragment format value _ =>
    if size : format.bytes=width.bytes then
      if ∀ index, bytes (index.cast size)=realBytes format value index then
        some (.real format value)
      else none
    else none
  | _ => none

noncomputable def decodeCandidate (type : ScalarType) (payload : EncodedScalar) : Option Scalar := by
  classical
  exact match type with
  | .pred=>none
  | .unsigned width | .signed width=>
    if size : payload.size=width.bytes then do
      let bits←decodeBits width.bytes (fun i=>payload.bytes (i.cast size.symm))
      pure (.bits width.bits (bits.cast width.bits_eq.symm))
    else none
  | .raw width=>
    if size : payload.size=width.bytes then
      let bytes : Fin width.bytes → SymbolicByte:=fun i=>payload.bytes (i.cast size.symm)
      match decodeBits width.bytes bytes with
      | some bits=>some (.bits width.bits (bits.cast width.bits_eq.symm))
      | none=>(decodeRawReal width bytes).orElse (fun _=>
        (decodeHalfRaw .f16 width bytes).orElse (fun _=>decodeHalfRaw .bf16 width bytes))
    else none
  | .float format=>
    if size : payload.size=format.bytes then do
      let value←decodeReal format (fun i=>payload.bytes (i.cast size.symm))
      pure (.real format value)
    else none

/-- Deterministic byte decoder plus an exact re-encoding check. The check is
against the supplied argument bytes, never against a kernel postcondition. -/
noncomputable def decodePayload (type : ScalarType) (payload : EncodedScalar) : Option Scalar := by
  classical
  exact do
    let value←decodeCandidate type payload
    if type.acceptsMemoryRead value ∧ encodeMemoryValue type value=some payload then some value else none

theorem decodePayload_sound (type : ScalarType) (payload : EncodedScalar) (value : Scalar)
    (decoded : decodePayload type payload=some value) :
    type.acceptsMemoryRead value ∧ encodeMemoryValue type value=some payload := by
  classical
  unfold decodePayload at decoded
  cases candidate : decodeCandidate type payload with
  | none=>simp [candidate] at decoded
  | some actual=>
    simp only [candidate,bind,Option.bind] at decoded
    split at decoded
    · cases decoded;assumption
    · cases decoded

/-- Resolve every byte of an argument footprint from the fixed input image.
No zero fill or oracle fallback is supplied for missing input bytes. -/
noncomputable def readBytes (image : EntryParameterImage) (address : ByteAddress)
    (size : Nat) (positive : 0<size) : Option EncodedScalar := by
  classical
  let bytes : Fin size → Option SymbolicByte:=fun i=>
    image ⟨address.space,address.offset+BitVec.ofNat 64 i.val⟩
  exact if address.offset.toNat+size≤2^64 ∧ ∀ i,(bytes i).isSome then
    some ⟨size,positive,fun i=>(bytes i).getD (.bits 0)⟩ else none

def storageShape : ScalarType → Option {size : Nat // 0<size}
  | .pred=>none
  | .raw width | .unsigned width | .signed width=>some ⟨width.bytes,by cases width <;> decide⟩
  | .float format=>some ⟨format.bytes,format.bytes_positive⟩

noncomputable def readValue (image : EntryParameterImage) (address : ByteAddress)
    (type : ScalarType) : Option (Scalar × EncodedScalar) := do
  let shape←storageShape type
  let payload←readBytes image address shape.val shape.property
  let value←decodePayload type payload
  pure (value,payload)

end EntryParameters
end PTX.Model
