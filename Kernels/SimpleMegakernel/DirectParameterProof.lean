import Common.Proof.Values.Integer16FrameRules
import Kernels.SimpleMegakernel.SourceProof
import Common.Proof.Execution.Memory.LoadSourceRules

namespace SimpleMegakernel.Unified
open PTX.Model
set_option maxHeartbeats 4000000

def slotAddress (slot : Fin 3) : ByteAddress := ⟨.kernelParam 0 0,parameterOffset slot⟩

theorem parameter_image_byte (p : Params) (slot : Fin 3) (i : Fin 8) :
    (memory p).entryParameters
      ⟨(slotAddress slot).space,(slotAddress slot).offset+BitVec.ofNat 64 i.val⟩=
      some (integerBytes 8 (parameterPointer p slot.val) i) := by
  fin_cases slot <;> fin_cases i <;>
    simp [memory,EntryParameters.imageOfBytes,slotAddress,parameterOffset,parameterByte,geometry,
      parameterPointer,integerBytes,bitBytes]
  all_goals rfl

theorem direct_parameter_bytes (p : Params) (slot : Fin 3) :
    EntryParameters.readBytes (memory p).entryParameters (slotAddress slot) 8 (by decide)=
      some ⟨8,by decide,integerBytes 8 (parameterPointer p slot.val)⟩ :=
  EntryParameters.readBytes_of_image (memory p).entryParameters (slotAddress slot)
    ⟨8,by decide,integerBytes 8 (parameterPointer p slot.val)⟩
    (by change (parameterOffset slot).toNat+8≤2^64;rw [parameterOffset_nat];have h:=slot.isLt;omega)
    (parameter_image_byte p slot)

theorem direct_parameter_value (p : Params) (slot : Fin 3) :
    EntryParameters.readValue (memory p).entryParameters (slotAddress slot) (.unsigned .w64)=
      some (.bits 64 (parameterPointer p slot.val),⟨8,by decide,integerBytes 8 (parameterPointer p slot.val)⟩) := by
  have decoded : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8,by decide,integerBytes 8 (parameterPointer p slot.val)⟩=
      some (.bits 64 (parameterPointer p slot.val)) := EntryParameters.decodePayload_unsigned .w64 (parameterPointer p slot.val)
  unfold EntryParameters.readValue
  change (EntryParameters.readBytes (memory p).entryParameters (slotAddress slot) 8 (by decide) >>= fun payload=>
    EntryParameters.decodePayload (.unsigned .w64) payload >>= fun value=>some (value,payload))=_
  rw [direct_parameter_bytes]
  dsimp only [bind,Option.bind]
  rw [decoded]

theorem direct_parameter_source (p : Params) (t : Tid) (O : Oracle) (query : Nat) (slot : Fin 3) :
    MachineState.readLoadValue (memory p) (thread t) O query .param
      (parameterOffset slot) (.unsigned .w64)=.ok (.bits 64 (parameterPointer p slot.val)) := by
  have resolved : (memory p).addressing.resolve (thread t) .param (parameterOffset slot)=
      some (slotAddress slot) := by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      truncate64,thread,geometry,coord,LaunchGeometry.threadId,slotAddress]
  simp only [MachineState.readLoadValue,↓reduceIte,resolved,bind,Except.bind,pure,Except.pure]
  change (match EntryParameters.readValue (memory p).entryParameters (slotAddress slot) (.unsigned .w64) with
    | some (value,_)=>Except.ok value
    | none=>Except.error (MachineFault.memory "missing or malformed kernel launch parameter"))=_
  rw [direct_parameter_value]

theorem actual_parameter_load (p : Params) (s : MachineState) (t : Tid)
    (slot : Fin 3) (dst : Register) (value : BitVec 64) (O : Oracle)
    (fixed : value=parameterPointer p slot.val) :
    s.evalLoad geometry (coord t) (memory p) O (parameterLoad slot dst)=
      .ok (parameterResult s t slot dst value) := by
  subst value
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (parameterPointer p slot.val))=
      some ⟨8,by decide,integerBytes 8 (parameterPointer p slot.val)⟩ := rfl
  have ha:=parameter_access_valid p t slot (parameterPointer p slot.val)
  dsimp [thread] at ha
  have source:=direct_parameter_source p t O s.query slot
  dsimp [thread] at source
  simp [MachineState.evalLoad,parameterLoad,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,source,he,IntegerWidth.bits,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,ha,parameterResult,
    MachineState.loadNextQuery,MachineState.emitMemory,MachineState.write,
    pure,bind,Except.bind,Except.pure]
  all_goals simp [thread,MachineState.advance]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl

theorem successful_parameter_load (p : Params) (s next : MachineState) (t : Tid)
    (slot : Fin 3) (dst : Register) (O : Oracle)
    (h : s.evalLoad geometry (coord t) (memory p) O (parameterLoad slot dst)=.ok next) :
    ∃ value : BitVec 64,value=parameterPointer p slot.val ∧
      next=parameterResult s t slot dst value := by
  refine ⟨parameterPointer p slot.val,rfl,?_⟩
  exact Except.ok.inj (h.symm.trans (actual_parameter_load p s t slot dst _ O rfl))

#print axioms parameter_image_byte
#print axioms direct_parameter_bytes
#print axioms direct_parameter_value
#print axioms direct_parameter_source
#print axioms actual_parameter_load
#print axioms successful_parameter_load
end SimpleMegakernel.Unified
