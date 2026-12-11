import Tests.Execution.TensorMapHistory.AccessProof
import Common.Proof.Execution.Memory.OrdinaryInputRules

namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 4096

def producerStart : MachineState := MachineState.initial (geometry 0) (coord 0)
def producerFirst : MachineState := parameterResult producerStart 0 ⟨0,by decide⟩ 0
def producerParameters : MachineState := parameterResult producerFirst 0 ⟨1,by decide⟩ 1

def replacement (old : TensorMap2D) : TensorMapReplaceData :=
  ⟨256,old,1024,descriptorAccess old,descriptorAccess {old with base:=1024}⟩
def producerUpdated (old : TensorMap2D) : MachineState :=
  {({producerParameters with events:=producerParameters.events++(replacement old).events (thread 0) producerParameters.instruction}).advance
    with query:=1}
def producerReleased (old : TensorMap2D) : MachineState :=
  {producerUpdated old with events:=(producerUpdated old).events++
    [(⟨.program ⟨thread 0,4,0,0⟩,.proxyFence
      ⟨.generic,.tensormap,.release,some .gpu,.global 0,none⟩⟩ : Event SymbolicByte)]}.advance

theorem replacement_valid (old : TensorMap2D) :
    (replacement old).Valid producerParameters (geometry 0) (coord 0) (memory 0)
      (producerOracle old) replaceSpec := by
  refine ⟨rfl,?_,?_,rfl,?_,rfl,?_,?_,?_⟩
  · simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
      replacement,replaceSpec,producerParameters,producerFirst,producerStart,parameterResult,parameterPointer,
      MachineState.write,MachineState.emitMemory,MachineState.advance,put,pure,bind,Except.bind,Except.pure]
  · simp [MachineState.operand,MachineState.bits,replacement,replaceSpec,producerParameters,parameterResult,
      parameterPointer,MachineState.write,put,bind,Except.bind]
  · exact descriptor_access 0 false 128 (by decide) (by decide) old
  · rw [checkEntryParameterWrite_no_windows (empty:=by rfl)]
    rfl
  · exact descriptor_access 0 false 128 (by decide) (by decide) {old with base:=1024}
  · simp [TensorMapReplaceData.operation,replacement,descriptorAccess,descriptorPayloadAccess,MemoryOperation.wellFormed,
      MemoryAttributes.wellFormed,Footprint.completelyOverlap]

theorem actual_producer_update (old : TensorMap2D) :
    producerParameters.evalTensorMapReplace (geometry 0) (coord 0) (memory 0)
      (producerOracle old) replaceSpec=.ok (producerUpdated old) := by
  have prepared:=prepareTensorMapReplace_of_data producerParameters (geometry 0) (coord 0)
    (memory 0) (producerOracle old) replaceSpec (replacement old) (replacement_valid old)
  simp only [evalTensorMapReplace,prepared,bind,Except.bind,pure,Except.pure]
  rfl

theorem producer_run_parameters (profile : MachineProfile) (O : Oracle) :
    MachineState.run producerProgram (geometry 0) (coord 0) profile (memory 0) O 2=
      producerParameters := by
  have first : MachineState.tick producerProgram (geometry 0) (coord 0) profile (memory 0) O producerStart=
      producerFirst := by
    change (match producerStart.evalLoad (geometry 0) (coord 0) (memory 0) O
      ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,0,⟨.immediate (.bits 64 (parameterOffset ⟨0,by decide⟩)),0⟩⟩ with
      | .ok next=>next | .error fault=>{producerStart with status:=.fault fault})=producerFirst
    rw [actual_parameter_load]
    rfl
  rw [MachineState.run,MachineState.run]
  change MachineState.tick producerProgram (geometry 0) (coord 0) profile (memory 0) O
    (MachineState.tick producerProgram (geometry 0) (coord 0) profile (memory 0) O producerStart)=_
  rw [first]
  change (match producerFirst.evalLoad (geometry 0) (coord 0) (memory 0) O
      ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,1,⟨.immediate (.bits 64 (parameterOffset ⟨1,by decide⟩)),0⟩⟩ with
      | .ok next=>next | .error fault=>{producerFirst with status:=.fault fault})=producerParameters
  rw [actual_parameter_load]
  rfl

theorem producer_run_updated (profile : MachineProfile) (old : TensorMap2D) :
    MachineState.run producerProgram (geometry 0) (coord 0) profile (memory 0) (producerOracle old) 3=
      producerUpdated old := by
  rw [MachineState.run,producer_run_parameters]
  change (match producerParameters.evalTensorMapReplace (geometry 0) (coord 0) (memory 0)
    (producerOracle old) replaceSpec with
    | .ok next=>next | .error fault=>{producerParameters with status:=.fault fault})=_
  rw [actual_producer_update]

theorem producer_run_released (profile : MachineProfile) (old : TensorMap2D) :
    MachineState.run producerProgram (geometry 0) (coord 0) profile (memory 0) (producerOracle old) 4=
      producerReleased old := by
  rw [MachineState.run,producer_run_updated]
  rfl

theorem producer_reaches_exit (profile : MachineProfile) (old : TensorMap2D) :
    (MachineState.run producerProgram (geometry 0) (coord 0) profile (memory 0) (producerOracle old) 5).status=.exited := by
  rw [MachineState.run,producer_run_released]
  rfl

#print axioms producer_run_parameters
#print axioms producer_run_updated
#print axioms producer_reaches_exit
end PTX.Model.Tests.TensorMapHistory
