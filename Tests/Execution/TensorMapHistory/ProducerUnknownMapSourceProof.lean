import Tests.Execution.TensorMapHistory.ProducerProof
import Tests.Execution.TensorMapHistory.SourceProof
import Common.Proof.Execution.Trace.RunRules
import Common.Proof.Execution.Trace.RunEventRules
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

/-- These literal operands are fixed host parameters, independently of the
Oracle used for ordinary descriptor memory. -/
theorem producer_update_pointer :
    producerParameters.memoryPointer (geometry 0) (coord 0) replaceSpec.address=.ok 256 := by
  rfl

theorem producer_update_base :
    (producerParameters.operand (geometry 0) (coord 0) replaceSpec.newBase >>= bits 64)=.ok 1024 := by
  rfl

/-- Invert the actual updater under ANY Oracle. The old object's fields are
not assumed to equal initial memory;that equality requires the memory laws. -/
theorem producer_unknown_map_source (oracle : Oracle) (next : MachineState)
    (success : producerParameters.evalTensorMapReplace (geometry 0) (coord 0)
      (memory 0) oracle replaceSpec=.ok next) :
    ∃ old,MachineState.readTensorMap2D oracle 0=.ok old ∧ next=producerUpdated old := by
  obtain ⟨data,valid,frame⟩:=MachineState.evalTensorMapReplace_data_provenance
    producerParameters next (geometry 0) (coord 0) (memory 0) oracle replaceSpec success
  have rawValue : data.raw=256:=Except.ok.inj (valid.address.symm.trans producer_update_pointer)
  have baseValue : data.newBase=1024:=Except.ok.inj (valid.replacement.symm.trans producer_update_base)
  have readValue : data.read=descriptorAccess data.old := by
    have checked:=valid.read
    rw [rawValue] at checked
    exact Except.ok.inj (checked.symm.trans (descriptor_access 0 false 128 (by decide) (by decide) data.old))
  have writeValue : data.write=descriptorAccess {data.old with base:=1024} := by
    have checked:=valid.write
    change makeMemoryAccess (memory 0) ((geometry 0).threadId (coord 0)) replaceSpec.space data.raw
      (tensorMapObjectBytes {data.old with base:=data.newBase})=.ok data.write at checked
    rw [rawValue,baseValue] at checked
    exact Except.ok.inj (checked.symm.trans (descriptor_access 0 false 128 (by decide) (by decide) {data.old with base:=1024}))
  have same : data=replacement data.old := by
    cases data with
    | mk raw old newBase read write=>
      dsimp only at rawValue baseValue readValue writeValue ⊢
      subst raw;subst newBase;subst read;subst write
      rfl
  refine ⟨data.old,valid.oldValue,?_⟩
  rw [frame,same]
  rfl

/-- Every completed actual producer has this exact finite operational normal
form. The Oracle descriptor is still unknown and may later be constrained
by the same shared candidate's original memory rules. -/
theorem completed_producer_unknown_map (profile : MachineProfile) (oracle : Oracle)
    (steps : Nat)
    (exited : (MachineState.run producerProgram (geometry 0) (coord 0) profile
      (memory 0) oracle steps).status=.exited) :
    ∃ old,MachineState.readTensorMap2D oracle 0=.ok old ∧ 5≤steps ∧
      MachineState.run producerProgram (geometry 0) (coord 0) profile (memory 0) oracle steps=
        MachineState.run producerProgram (geometry 0) (coord 0) profile (memory 0) (producerOracle old) 5 := by
  have atTwo:=producer_run_parameters profile oracle
  have running : (MachineState.run producerProgram (geometry 0) (coord 0) profile
      (memory 0) oracle 2).status=.running := by rw [atTwo];rfl
  have bound:=MachineState.running_index_before_exit producerProgram (geometry 0)
    (coord 0) profile (memory 0) oracle steps 2 exited running
  have fetched : producerProgram[(MachineState.run producerProgram (geometry 0)
      (coord 0) profile (memory 0) oracle 2).pc]?=some ⟨none,.tensorMapReplace replaceSpec⟩ := by
    rw [atTwo];rfl
  obtain ⟨next,evaluated,atThree⟩:=MachineState.run_unconditional_opcode_success_of_exit
    producerProgram (geometry 0) (coord 0) profile (memory 0) oracle steps 2
      (.tensorMapReplace replaceSpec) exited bound running fetched
  rw [atTwo] at evaluated
  change producerParameters.evalTensorMapReplace (geometry 0) (coord 0)
    (memory 0) oracle replaceSpec=.ok next at evaluated
  obtain ⟨old,chosen,rfl⟩:=producer_unknown_map_source oracle next evaluated
  have atFour : MachineState.run producerProgram (geometry 0) (coord 0) profile
      (memory 0) oracle 4=producerReleased old := by
    rw [MachineState.run,atThree]
    rfl
  have fourRunning : (MachineState.run producerProgram (geometry 0) (coord 0) profile
      (memory 0) oracle 4).status=.running := by rw [atFour];rfl
  have enough:=MachineState.running_index_before_exit producerProgram (geometry 0)
    (coord 0) profile (memory 0) oracle steps 4 exited fourRunning
  have atFive : MachineState.run producerProgram (geometry 0) (coord 0) profile
      (memory 0) oracle 5=MachineState.run producerProgram (geometry 0) (coord 0) profile
        (memory 0) (producerOracle old) 5 := by
    rw [MachineState.run,atFour,MachineState.run,producer_run_released]
    rfl
  have fiveExited : (MachineState.run producerProgram (geometry 0) (coord 0) profile
      (memory 0) oracle 5).status=.exited := by
    rw [atFive]
    exact producer_reaches_exit profile old
  have final:=MachineState.run_after_exit producerProgram (geometry 0) (coord 0)
    profile (memory 0) oracle 5 (steps-5) fiveExited
  have total : 5+(steps-5)=steps:=by omega
  rw [total] at final
  exact ⟨old,chosen,by omega,final.trans atFive⟩

#print axioms producer_update_pointer
#print axioms producer_update_base
#print axioms producer_unknown_map_source
#print axioms completed_producer_unknown_map
end PTX.Model.Tests.TensorMapHistory
