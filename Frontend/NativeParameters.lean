import Frontend.Launch
import Common.PTX.NativeFloatInput

namespace PTX.Model.Source

/-- Actual supplied bytes only: a short host buffer is an error, never
zero-filled. Slot offsets are explicit ABI relocations, not assumed to be
the driver's unique canonical packing. -/
def nativeParameterSlice (buffer : List (BitVec 8)) (start size : Nat) : M (List (BitVec 8)) :=
  if start+size≤buffer.length then .ok ((buffer.drop start).take size)
  else .error "native parameter buffer is shorter than the declared ABI extent"

theorem nativeParameterSlice_length (buffer : List (BitVec 8)) (start size : Nat)
    (bytes : List (BitVec 8)) (read : nativeParameterSlice buffer start size=.ok bytes) :
    bytes.length=size := by
  unfold nativeParameterSlice at read
  split at read
  · have same:=Except.ok.inj read
    subst bytes
    simp only [List.length_take,List.length_drop]
    omega
  · cases read

/-- Normalize one finite floating input into the paper's exact-real byte
abstraction. This is an input conversion, not an IEEE arithmetic model or
arbitrary integer/floating bit reinterpretation semantics. -/
noncomputable def nativeFloatParameterWrites (buffer : List (BitVec 8))
    (format : FloatFormat) (offset : Nat) : M (List (Nat × SymbolicByte)) := do
  let bytes←nativeParameterSlice buffer offset format.bytes
  if size : bytes.length=format.bytes then
    let word:=EntryParameters.assembleLittleEndian format.bytes
      (fun i=>bytes[i.val]'(by rw [size];exact i.isLt))
    let some rational:=NativeFloatInput.decodeFinite format word
      | throw "native floating input is nonfinite or has an unsupported host encoding"
    pure ((List.finRange format.bytes).map fun i=>
      (offset+i.val,realBytes format (rational : ℝ) i))
  else throw "native parameter slice has inconsistent byte count"

/-- Every successful native slice of a floating word is converted using
the actually decoded rational value and the existing realBytes encoder. -/
theorem nativeFloatParameterWrites_of_slice (buffer : List (BitVec 8))
    (format : FloatFormat) (offset : Nat) (bytes : Fin format.bytes → BitVec 8)
    (value : ℚ)
    (slice : nativeParameterSlice buffer offset format.bytes=.ok (List.ofFn bytes))
    (decoded : NativeFloatInput.decodeFinite format
      (EntryParameters.assembleLittleEndian format.bytes bytes)=some value) :
    nativeFloatParameterWrites buffer format offset=.ok
      ((List.finRange format.bytes).map fun i=>
        (offset+i.val,realBytes format (value : ℝ) i)) := by
  simp [nativeFloatParameterWrites,slice,decoded,bind,Except.bind,pure,Except.pure]

noncomputable def nativeParameterSlotWrites (buffer : List (BitVec 8))
    (slot : ParameterSlot) : M (List (Nat × SymbolicByte)) := do
  let type←sourceScalarType (String.ofList (slot.declaration.typeToken.toList.drop 1))
  match type with
  | .float format=>
    unless slot.declaration.width=8*format.bytes do
      throw "native floating parameter width disagrees with its declared encoding"
    let groups←(List.range slot.declaration.count).mapM fun element=>
      nativeFloatParameterWrites buffer format (slot.offset+element*format.bytes)
    pure groups.flatten
  | .pred=>throw "native entry parameters cannot use predicate storage"
  | _=>
    let _←nativeParameterSlice buffer slot.offset slot.declaration.bytes
    pure []

/-- Native buffer to the existing immutable entry image. Layout validity,
source declarations and byte availability are checked before conversion.
Integer/pointer/raw data and supplied padding retain their actual bits;
typed finite floating slots become symbolic exact-real fragments.
Tensor-map binary decoding and arbitrary floating bit aliases are separate
unimplemented boundaries, not guessed by this adapter. -/
noncomputable def nativeParameterBytes (width : AddressWidth) (layout : ParameterLayout)
    (buffer : List (BitVec 8)) : M (List SymbolicByte) := do
  unless layout.validFor (layout.slots.map ParameterSlot.declaration) width do
    throw "native parameter layout violates the source ABI obligations"
  let raw←nativeParameterSlice buffer 0 layout.bytes
  let groups←layout.slots.mapM (nativeParameterSlotWrites buffer)
  let writes:=groups.flatten
  unless (writes.map Prod.fst).Nodup do
    throw "native parameter slots overlap after typed normalization"
  pure (raw.mapIdx fun i byte=>
    ((writes.find? (fun entry=>entry.1==i)).map Prod.snd).getD (.bits byte))

/-- Raw/integer slots require no typed patches: their actual bytes are
already retained by the native buffer. The availability check remains. -/
theorem nativeParameterSlotWrites_integer (buffer : List (BitVec 8))
    (slot : ParameterSlot) (type : ScalarType)
    (decoded : sourceScalarType (String.ofList (slot.declaration.typeToken.toList.drop 1))=.ok type)
    (integer : ∃ width,type=.raw width ∨ type=.unsigned width ∨ type=.signed width)
    (available : slot.offset+slot.declaration.bytes≤buffer.length) :
    nativeParameterSlotWrites buffer slot=.ok [] := by
  have normalized : sourceScalarType (String.ofList slot.declaration.typeToken.toList.tail)=.ok type := by
    simpa using decoded
  rcases integer with ⟨width,rfl | rfl | rfl⟩ <;>
    simp [nativeParameterSlotWrites,normalized,nativeParameterSlice,available,bind,Except.bind,pure,Except.pure]

/-- A checked native layout whose slots need no floating patches preserves
the supplied buffer prefix, without normalizing any symbolic word values. -/
theorem nativeParameterBytes_of_empty_writes
    (width : AddressWidth) (layout : ParameterLayout) (buffer : List (BitVec 8))
    (groups : List (List (Nat × SymbolicByte)))
    (valid : layout.validFor (layout.slots.map ParameterSlot.declaration) width=true)
    (available : layout.bytes≤buffer.length)
    (checked : layout.slots.mapM (nativeParameterSlotWrites buffer)=.ok groups)
    (empty : groups.flatten=[]) :
    nativeParameterBytes width layout buffer=.ok
      ((buffer.take layout.bytes).mapIdx fun _ byte=>SymbolicByte.bits byte) := by
  simp [nativeParameterBytes,valid,nativeParameterSlice,available,checked,empty,
    bind,Except.bind,pure,Except.pure]

noncomputable def nativeEntryParameterImage (launch : LaunchId) (width : AddressWidth)
    (layout : ParameterLayout) (buffer : List (BitVec 8)) : M EntryParameterImage := do
  let bytes←nativeParameterBytes width layout buffer
  pure (EntryParameters.imageOfBytes launch bytes.length (fun i=>bytes[i.val]))

theorem nativeEntryParameterImage_of_bytes (launch : LaunchId) (width : AddressWidth)
    (layout : ParameterLayout) (buffer : List (BitVec 8)) (bytes : List SymbolicByte)
    (normalized : nativeParameterBytes width layout buffer=.ok bytes) :
    nativeEntryParameterImage launch width layout buffer=.ok
      (EntryParameters.imageOfBytes launch bytes.length (fun i=>bytes[i.val])) := by
  simp only [nativeEntryParameterImage,normalized,bind,Except.bind,pure,Except.pure]

theorem nativeEntryParameterImage_of_fn (launch : LaunchId) (width : AddressWidth)
    (layout : ParameterLayout) (buffer : List (BitVec 8)) (size : Nat)
    (bytes : Fin size → SymbolicByte)
    (normalized : nativeParameterBytes width layout buffer=.ok (List.ofFn bytes)) :
    nativeEntryParameterImage launch width layout buffer=.ok
      (EntryParameters.imageOfBytes launch size bytes) := by
  have constructed:=nativeEntryParameterImage_of_bytes launch width layout buffer
    (List.ofFn bytes) normalized
  have same : EntryParameters.imageOfBytes launch (List.ofFn bytes).length
      (fun i=>(List.ofFn bytes)[i.val])=EntryParameters.imageOfBytes launch size bytes := by
    funext address
    simp [EntryParameters.imageOfBytes]
  exact constructed.trans (congrArg Except.ok same)

/-- Checked source and its actual parameter relocations select the ABI
layout. The resulting input image enters the SAME source-launch adapter,
common step and direct ld.param semantics. No expected value or result
callback, Oracle or alternate consistency predicate is an argument. -/
noncomputable def decodeNativeParameterSourceLaunch (sourceModule : PTX.Syntax.Module)
    (symbols : List AddressSymbol) (model : SourceModelConfig)
    (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (initial : InitialMemory)
    (buffer : List (BitVec 8)) : M KernelLaunch := do
  let source←decodeSingleEntryModule sourceModule symbols model
  let image←nativeEntryParameterImage geometry.launch source.header.addressWidth source.abi.layout buffer
  decodeSourceLaunch sourceModule symbols model geometry profile
    {memory with entryParameters:=image} initial

/-- Compose checked source decoding, actual byte normalization and the
existing launch checks, without specializing the buffer contents. -/
theorem decodeNativeParameterSourceLaunch_of_checks
    (sourceModule : PTX.Syntax.Module) (symbols : List AddressSymbol)
    (model : SourceModelConfig) (source : CheckedSourceEntry)
    (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (initial : InitialMemory)
    (buffer : List (BitVec 8)) (image : EntryParameterImage) (kernel : KernelLaunch)
    (decoded : decodeSingleEntryModule sourceModule symbols model=.ok source)
    (normalized : nativeEntryParameterImage geometry.launch source.header.addressWidth source.abi.layout buffer=.ok image)
    (launched : decodeSourceLaunch sourceModule symbols model geometry profile
      {memory with entryParameters:=image} initial=.ok kernel) :
    decodeNativeParameterSourceLaunch sourceModule symbols model geometry profile
      memory initial buffer=.ok kernel := by
  simpa only [decodeNativeParameterSourceLaunch,decoded,normalized,bind,Except.bind] using launched

/-- Successful native input cannot bypass the existing source-launch
interface and its checks. This does not prove a driver ABI correspondence. -/
theorem decodeNativeParameterSourceLaunch_sound
    (sourceModule : PTX.Syntax.Module) (symbols : List AddressSymbol)
    (model : SourceModelConfig) (geometry : LaunchGeometry) (profile : MachineProfile)
    (memory : MemoryEnvironment) (initial : InitialMemory)
    (buffer : List (BitVec 8)) (kernel : KernelLaunch)
    (success : decodeNativeParameterSourceLaunch sourceModule symbols model geometry
      profile memory initial buffer=.ok kernel) :
    ∃ source image,
      decodeSingleEntryModule sourceModule symbols model=.ok source ∧
      nativeEntryParameterImage geometry.launch source.header.addressWidth source.abi.layout buffer=.ok image ∧
      decodeSourceLaunch sourceModule symbols model geometry profile
        {memory with entryParameters:=image} initial=.ok kernel := by
  unfold decodeNativeParameterSourceLaunch at success
  cases decoded : decodeSingleEntryModule sourceModule symbols model with
  | error reason=>simp [decoded,bind,Except.bind] at success
  | ok source=>
    cases normalized : nativeEntryParameterImage geometry.launch source.header.addressWidth source.abi.layout buffer with
    | error reason=>simp [decoded,normalized,bind,Except.bind] at success
    | ok image=>
      exact ⟨source,image,rfl,normalized,by
        simpa only [decoded,normalized,bind,Except.bind] using success⟩

#print axioms decodeNativeParameterSourceLaunch_sound
end PTX.Model.Source
