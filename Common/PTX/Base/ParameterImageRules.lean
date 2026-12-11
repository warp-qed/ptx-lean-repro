import Common.PTX.Base.ParameterInputRules

namespace PTX.Model.EntryParameters
set_option maxHeartbeats 2000000

/-- A successful fixed-image read contains the actual supplied bytes; the
unreachable getD default in readBytes cannot fabricate a missing byte. -/
theorem readBytes_image (image : EntryParameterImage) (address : ByteAddress)
    (size : Nat) (positive : 0<size) (payload : EncodedScalar)
    (read : readBytes image address size positive=some payload) :
    payload.size=size ∧ address.offset.toNat+size≤2^64 ∧
      ∀ i : Fin payload.size,
        image ⟨address.space,address.offset+BitVec.ofNat 64 i.val⟩=some (payload.bytes i) := by
  classical
  unfold readBytes at read
  dsimp only at read
  split at read
  · rename_i valid
    cases read
    refine ⟨rfl,valid.1,?_⟩
    intro i
    have present:=valid.2 i
    cases entry : image ⟨address.space,address.offset+BitVec.ofNat 64 i.val⟩ with
    | none=>simp [entry] at present
    | some byte=>simp [entry]
  · cases read

theorem readValue_image (image : EntryParameterImage) (address : ByteAddress)
    (type : ScalarType) (value : Scalar) (payload : EncodedScalar)
    (read : readValue image address type=some (value,payload)) :
    ∀ i : Fin payload.size,
      image ⟨address.space,address.offset+BitVec.ofNat 64 i.val⟩=some (payload.bytes i) := by
  unfold readValue at read
  cases hshape : storageShape type with
  | none=>simp [hshape] at read
  | some shape=>
    cases bytes : readBytes image address shape.val shape.property with
    | none=>simp [hshape,bytes] at read
    | some actual=>
      cases decoded : decodePayload type actual with
      | none=>simp [hshape,bytes,decoded] at read
      | some result=>
        have actualBytes:=(readBytes_image image address _ _ actual bytes).2.2
        simp [hshape,bytes,decoded] at read
        rcases read with ⟨rfl,rfl⟩
        exact actualBytes

theorem decodeReal_realBytes (format : FloatFormat) (value : ℝ) :
    decodeReal format (realBytes format value)=some value := by
  classical
  by_cases zero : value=0
  · subst value
    simp [decodeReal,realBytes]
  · have notZero : ¬∀ i,realBytes format value i=.bits 0 := by
      intro allZero
      have first:=allZero ⟨0,format.bytes_positive⟩
      simp [realBytes,zero] at first
    unfold decodeReal
    rw [if_neg notZero]
    simp [realBytes,zero]

theorem decodeCandidate_float (format : FloatFormat) (value : ℝ) :
    decodeCandidate (.float format) ⟨format.bytes,format.bytes_positive,realBytes format value⟩=
      some (.real format value) := by
  unfold decodeCandidate
  dsimp only
  rw [dif_pos rfl]
  change (decodeReal format (realBytes format value) >>= fun result=>
    some (Scalar.real format result))=_
  rw [decodeReal_realBytes]
  rfl

theorem decodePayload_float (format : FloatFormat) (value : ℝ) :
    decodePayload (.float format) ⟨format.bytes,format.bytes_positive,realBytes format value⟩=
      some (.real format value) := by
  classical
  simp [decodePayload,decodeCandidate_float,ScalarType.acceptsMemoryRead,ScalarType.accepts,encodeMemoryValue]

#print axioms readBytes_image
#print axioms readValue_image
#print axioms decodeReal_realBytes
#print axioms decodeCandidate_float
#print axioms decodePayload_float
end PTX.Model.EntryParameters
