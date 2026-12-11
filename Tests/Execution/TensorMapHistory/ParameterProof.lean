import Tests.Execution.TensorMapHistory.Model
import Common.PTX.Base.ParameterInputRules
import Common.Proof.Execution.Memory.ParameterAddressRules
import Common.Proof.Values.Integer16FrameRules
import Mathlib.Tactic.FinCases

namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 4096

def parameterPointer (slot : Fin 2) : BitVec 64 := if slot.val=0 then 256 else 1024
def parameterOffset (slot : Fin 2) : BitVec 64 := BitVec.ofNat 64 (8*slot.val)
def parameterAddress (grid : Nat) (slot : Fin 2) : ByteAddress :=
  ⟨.kernelParam 0 grid,parameterOffset slot⟩
def parameterAccess (grid : Nat) (slot : Fin 2) : MemoryAccess SymbolicByte :=
  ⟨⟨.kernelParam 0 grid,parameterOffset slot,8,by decide,by
      have hs:=slot.isLt
      change (8*slot.val)%2^64+8≤2^64
      omega⟩,integerBytes 8 (parameterPointer slot)⟩

theorem parameter_image_byte (grid : Nat) (slot : Fin 2) (i : Fin 8) :
    (memory grid).entryParameters
      ⟨(parameterAddress grid slot).space,(parameterAddress grid slot).offset+BitVec.ofNat 64 i.val⟩=
      some (integerBytes 8 (parameterPointer slot) i) := by
  fin_cases slot <;> fin_cases i <;>
    simp [memory,EntryParameters.imageOfBytes,parameterAddress,parameterOffset,parameterPointer,
      geometry,integerBytes,bitBytes]

theorem parameter_bytes (grid : Nat) (slot : Fin 2) :
    EntryParameters.readBytes (memory grid).entryParameters (parameterAddress grid slot) 8 (by decide)=
      some ⟨8,by decide,integerBytes 8 (parameterPointer slot)⟩ :=
  EntryParameters.readBytes_of_image (memory grid).entryParameters (parameterAddress grid slot)
    ⟨8,by decide,integerBytes 8 (parameterPointer slot)⟩
    (by have hs:=slot.isLt;change (8*slot.val)%2^64+8≤2^64;omega)
    (parameter_image_byte grid slot)

theorem parameter_value (grid : Nat) (slot : Fin 2) :
    EntryParameters.readValue (memory grid).entryParameters (parameterAddress grid slot) (.unsigned .w64)=
      some (.bits 64 (parameterPointer slot),⟨8,by decide,integerBytes 8 (parameterPointer slot)⟩) := by
  unfold EntryParameters.readValue
  change (EntryParameters.readBytes (memory grid).entryParameters (parameterAddress grid slot) 8 (by decide) >>= fun payload=>
    EntryParameters.decodePayload (.unsigned .w64) payload >>= fun value=>some (value,payload))=_
  rw [parameter_bytes]
  dsimp only [bind,Option.bind]
  have decoded : EntryParameters.decodePayload (.unsigned .w64)
      ⟨8,by decide,integerBytes 8 (parameterPointer slot)⟩=some (.bits 64 (parameterPointer slot)) :=
    EntryParameters.decodePayload_unsigned .w64 (parameterPointer slot)
  rw [decoded]

theorem parameter_source (grid : Nat) (slot : Fin 2) (O : Oracle) (q : Nat) :
    MachineState.readLoadValue (memory grid) (thread grid) O q .param
      (parameterOffset slot) (.unsigned .w64)=.ok (.bits 64 (parameterPointer slot)) := by
  have resolved : (memory grid).addressing.resolve (thread grid) .param (parameterOffset slot)=
      some (parameterAddress grid slot) := by
    simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      AddressModel.truncate64_eq,thread,geometry,coord,LaunchGeometry.threadId,parameterAddress]
  simp only [MachineState.readLoadValue,↓reduceIte,resolved,bind,Except.bind,pure,Except.pure]
  change (match EntryParameters.readValue (memory grid).entryParameters (parameterAddress grid slot) (.unsigned .w64) with
    | some (value,_)=>Except.ok value
    | none=>Except.error (MachineFault.memory "missing or malformed kernel launch parameter"))=_
  rw [parameter_value]

theorem parameter_access (grid : Nat) (slot : Fin 2) :
    MachineState.makeMemoryAccess (memory grid) (thread grid) .param (parameterOffset slot)
      ⟨8,by decide,integerBytes 8 (parameterPointer slot)⟩ 8=.ok (parameterAccess grid slot) := by
  apply MachineState.makeMemoryAccess_of_valid (hinput:=by rfl) _ _ _ _ _ 8
    (parameterAddress grid slot)
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
      AddressModel.truncate64_eq,thread,geometry,coord,LaunchGeometry.threadId,parameterAddress]
  · decide
  · fin_cases slot <;> decide
  · dsimp only [parameterAddress]
    fin_cases slot <;> decide
  · intro i
    fin_cases slot <;> fin_cases i <;>
      simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
        AddressWidths.forSpace,AddressModel.truncate64_eq,Footprint.byteAt,parameterAddress,parameterOffset,
        thread,geometry,coord,LaunchGeometry.threadId]
  · intro i
    fin_cases slot <;> fin_cases i <;>
      simp [memory,Footprint.byteAt,parameterAddress,parameterOffset]

def parameterResult (s : MachineState) (grid : Nat) (slot : Fin 2) (dst : Register) : MachineState :=
  ((s.emitMemory (geometry grid) (coord grid)
    ⟨.gpuThread (thread grid),.load,⟨.weak,none,.generic⟩,some (parameterAccess grid slot),none⟩).advance
      ).write dst (.bits 64 (parameterPointer slot))

theorem actual_parameter_load (s : MachineState) (grid : Nat) (slot : Fin 2) (dst : Register) (O : Oracle) :
    s.evalLoad (geometry grid) (coord grid) (memory grid) O
      ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,dst,
        ⟨.immediate (.bits 64 (parameterOffset slot)),0⟩⟩=
      .ok (parameterResult s grid slot dst) := by
  have he : encodeMemoryValue (.unsigned .w64) (.bits 64 (parameterPointer slot))=
      some ⟨8,by decide,integerBytes 8 (parameterPointer slot)⟩ := rfl
  have ha:=parameter_access grid slot
  have source:=parameter_source grid slot O s.query
  dsimp [thread] at ha source
  simp [MachineState.evalLoad,MachineState.memoryPointer,MachineState.pointerBits,
    MachineState.operand,source,he,IntegerWidth.bits,ordinaryMemorySemanticsIn,
    MemoryOperation.wellFormed,MemoryAttributes.wellFormed,ha,parameterResult,
    MachineState.loadNextQuery,MachineState.emitMemory,MachineState.write,
    pure,bind,Except.bind,Except.pure]
  all_goals simp [thread,MachineState.advance]
  all_goals exact MachineState.writeMemoryValue_of_noninteger16 _ _ _ _ rfl

#print axioms actual_parameter_load
#print axioms parameter_source
end PTX.Model.Tests.TensorMapHistory
