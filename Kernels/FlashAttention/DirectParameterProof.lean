import Common.Proof.Values.Integer16FrameRules
import Kernels.FlashAttention.SourceProof
import Common.Proof.Execution.Memory.ParameterLoadSourceRules

namespace FlashAttention
open PTX.Model
set_option maxHeartbeats 4000000

def slotAddress (p : Params) (slot : ParameterSlot) : ByteAddress :=
  ⟨.kernelParam p.launch.device p.launch.grid,BitVec.ofNat 64 (slotOffset slot)⟩

def argumentSource {initial : InitialMemory} (p : Params) (slot : ParameterSlot)
    (argument : ParameterArgument slot) : Prop :=
  EntryParameters.readValue (memory (initial:=initial) p).entryParameters
    (slotAddress p slot) (slotType slot)=some (argument.value,argument.encoded)

def parameterValueSource {initial : InitialMemory} (p : Params) (slot : ParameterSlot)
    (value : Scalar) : Prop :=
  ∃ payload,EntryParameters.readValue (memory (initial:=initial) p).entryParameters
    (slotAddress p slot) (slotType slot)=some (value,payload)

theorem argument_source_value_unique {initial : InitialMemory} (p : Params)
    (slot : ParameterSlot) (argument : ParameterArgument slot) (value : Scalar)
    (source : argumentSource (initial:=initial) p slot argument)
    (other : parameterValueSource (initial:=initial) p slot value) : argument.value=value := by
  obtain ⟨payload,read⟩:=other
  exact congrArg Prod.fst (Option.some.inj (source.symm.trans read))

theorem parameter_value_source_unique {initial : InitialMemory} (p : Params)
    (slot : ParameterSlot) (left right : Scalar)
    (a : parameterValueSource (initial:=initial) p slot left)
    (b : parameterValueSource (initial:=initial) p slot right) : left=right := by
  obtain ⟨first,readA⟩:=a
  obtain ⟨second,readB⟩:=b
  exact congrArg Prod.fst (Option.some.inj (readA.symm.trans readB))

theorem parameter_image_byte {initial : InitialMemory} (p : Params) (slot : ParameterSlot)
    (payload : EncodedScalar) (size : payload.size=slotSize slot) (i : Fin payload.size) :
    (memory (initial:=initial) p).entryParameters
      ⟨(slotAddress p slot).space,(slotAddress p slot).offset+BitVec.ofNat 64 i.val⟩=
      some (initial ⟨4,slotOffset slot+i.val⟩) := by
  have hi : i.val<slotSize slot:=by rw [←size];exact i.isLt
  have bound : slotOffset slot+i.val<48:=by
    fin_cases slot <;> simp [slotOffset,slotSize] at hi ⊢ <;> omega
  have modEq : (slotOffset slot+i.val)%18446744073709551616=slotOffset slot+i.val:=
    Nat.mod_eq_of_lt (by omega)
  simp [memory,EntryParameters.imageOfBytes,slotAddress,BitVec.add_def,
    BitVec.toNat_ofNat,modEq,bound]

theorem parameter_source_bytes {initial : InitialMemory} (p : Params) (slot : ParameterSlot)
    (value : Scalar) (payload : EncodedScalar) (size : payload.size=slotSize slot)
    (source : EntryParameters.readValue (memory (initial:=initial) p).entryParameters
      (slotAddress p slot) (slotType slot)=some (value,payload)) :
    ∀ i : Fin payload.size,payload.bytes i=initial ⟨4,slotOffset slot+i.val⟩ := by
  intro i
  have bytes:=EntryParameters.readValue_image _ _ _ _ _ source i
  exact Option.some.inj (bytes.symm.trans (parameter_image_byte p slot payload size i))

theorem parameter_resolved {initial : InitialMemory} (p : Params)
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (memory (initial:=initial) p).addressing.resolve ((geometry p).threadId thread) .param
      (BitVec.ofNat 64 (slotOffset slot))=some (slotAddress p slot) := by
  simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
    truncate64,geometry,LaunchGeometry.threadId,slotAddress]

theorem direct_parameter_source {initial : InitialMemory} (p : Params)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (query : Nat) (slot : ParameterSlot)
    (value : Scalar) (payload : EncodedScalar)
    (source : EntryParameters.readValue (memory (initial:=initial) p).entryParameters
      (slotAddress p slot) (slotType slot)=some (value,payload)) :
    MachineState.readLoadValue (memory (initial:=initial) p) ((geometry p).threadId thread)
      O query .param (BitVec.ofNat 64 (slotOffset slot)) (slotType slot)=.ok value := by
  have resolved:=parameter_resolved (initial:=initial) p thread slot
  simp only [MachineState.readLoadValue,↓reduceIte,resolved,bind,Except.bind,pure,Except.pure]
  change (match EntryParameters.readValue (memory (initial:=initial) p).entryParameters
      (slotAddress p slot) (slotType slot) with
    | some (actual,_)=>Except.ok actual
    | none=>Except.error (MachineFault.memory "missing or malformed kernel launch parameter"))=_
  rw [source]

@[simp] theorem parameter_slot_integer16_type (slot : ParameterSlot) :
    MachineState.integer16Type (slotType slot)=false := by
  fin_cases slot <;> rfl

theorem actual_parameter_load {initial : InitialMemory} (p : Params)
    (thread : ThreadCoord (geometry p)) (s : MachineState) (slot : ParameterSlot)
    (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot)
    (_typed : (slotType slot).accepts value) (encoding : encodeMemoryValue (slotType slot) value=some encoded)
    (O : Oracle)
    (source : EntryParameters.readValue (memory (initial:=initial) p).entryParameters
      (slotAddress p slot) (slotType slot)=some (value,encoded)) :
    s.evalLoad (geometry p) thread (memory (initial:=initial) p) O (parameterLoad slot)=
      .ok (parameterResult p thread s slot value encoded hsize) := by
  have access:=parameter_access_valid (initial:=initial) p thread slot encoded hsize
  have notWide : ¬8<encoded.size:=by rw [hsize];fin_cases slot <;> simp [slotSize]
  have pointer : s.memoryPointer (geometry p) thread (parameterLoad slot).address=
      .ok (BitVec.ofNat 64 (slotOffset slot)) := by
    change Except.ok ((BitVec.ofNat 64 (slotOffset slot)).setWidth 64+0)=_
    simp
  have valueSource:=direct_parameter_source p thread O s.query slot value encoded source
  simp only [MachineState.evalLoad]
  rw [pointer]
  simp [parameterLoad,valueSource,encoding,notWide,access,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,parameterResult,
    MachineState.loadNextQuery,MachineState.emitMemory,MachineState.advance,MachineState.write,
    pure,bind,Except.bind,Except.pure]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ (parameter_slot_integer16_type slot)


theorem parameter_encoding_size (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar)
    (ht : (slotType slot).accepts value) (he : encodeMemoryValue (slotType slot) value=some encoded) :
    encoded.size=slotSize slot := by
  fin_cases slot <;> cases value <;>
    simp_all [slotType,slotSize,ScalarType.accepts,encodeMemoryValue,encodeBitScalar,encodeInteger]
  all_goals rw [←he];simp_all [IntegerWidth.bytes,IntegerWidth.bits,FloatFormat.bytes]
  all_goals cases ht;rfl


theorem successful_parameter_load {initial : InitialMemory} (p : Params)
    (thread : ThreadCoord (geometry p)) (s next : MachineState) (slot : ParameterSlot) (O : Oracle)
    (success : s.evalLoad (geometry p) thread (memory (initial:=initial) p) O (parameterLoad slot)=.ok next) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot),
      EntryParameters.readValue (memory (initial:=initial) p).entryParameters
        (slotAddress p slot) (slotType slot)=some (value,encoded) ∧
      (slotType slot).accepts value ∧ encodeMemoryValue (slotType slot) value=some encoded ∧
      next=parameterResult p thread s slot value encoded size := by
  obtain ⟨raw,value,encoded,access,pointer,read,typed,encoding,rest⟩:=
    MachineState.evalLoad_data_provenance s next (geometry p) thread (memory (initial:=initial) p)
      O (parameterLoad slot) success
  have expected : s.memoryPointer (geometry p) thread (parameterLoad slot).address=
      .ok (BitVec.ofNat 64 (slotOffset slot)) := by
    change Except.ok ((BitVec.ofNat 64 (slotOffset slot)).setWidth 64+0)=_
    simp
  have rawEq : raw=BitVec.ofNat 64 (slotOffset slot):=Except.ok.inj (pointer.symm.trans expected)
  subst raw
  change MachineState.readLoadValue (memory (initial:=initial) p) ((geometry p).threadId thread)
    O s.query .param (BitVec.ofNat 64 (slotOffset slot)) (slotType slot)=.ok value at read
  obtain ⟨payload,source⟩:=MachineState.readLoadValue_parameter_source
    (memory (initial:=initial) p) ((geometry p).threadId thread) O s.query _
    (slotType slot) value (slotAddress p slot) (parameter_resolved p thread slot)
    ⟨p.launch.device,p.launch.grid,rfl⟩ read
  have payloadEncoding:=(EntryParameters.readValue_sound _ _ _ _ _ source).2
  have payloadEq : payload=encoded:=Option.some.inj (payloadEncoding.symm.trans encoding)
  subst payload
  have strictTyped : (slotType slot).accepts value := by
    fin_cases slot <;> exact typed
  have size:=parameter_encoding_size slot value encoded strictTyped encoding
  exact ⟨value,encoded,size,source,strictTyped,encoding,Except.ok.inj
    (success.symm.trans (actual_parameter_load p thread s slot value encoded size strictTyped encoding O source))⟩

#print axioms argument_source_value_unique
#print axioms parameter_image_byte
#print axioms parameter_source_bytes
#print axioms direct_parameter_source
#print axioms actual_parameter_load
#print axioms successful_parameter_load
end FlashAttention
