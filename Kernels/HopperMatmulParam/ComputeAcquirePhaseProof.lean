import Kernels.HopperMatmulParam.ComputeSuccessfulAcquireProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- The real successful wait selects a completed primary phase of the actual
opaque barrier history. Equality with this loop's tile generation remains
a separate obligation; parity alone is deliberately insufficient. -/
theorem compute_acquire_selects_completed_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (admitted : KernelAdmitted (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (start : Nat)
    (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.execution.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.execution.oracle thread) start snapshot)
    (pc : entry.pc=24) (running : entry.status=.running) (operation : Nat)
    (operationHere : (w.graph e).wgmmaIssue? operation=some
      (⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩,
        ⟨multiplySpec.n,snapshot.data.record (descriptorPrefix counter snapshot.waited 5)⟩)) :
    ∃ (waitId instruction : Nat) (object : PhysicalByte) (index : Nat) (state : MBarrierCounts),
      (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter instruction) ∧
      ExecutionGraph.mbarrierPosition w.mbarriers object index waitId ∧
      (w.graph e).layout (objectAddress p thread (stageIndex counter))=some object ∧
      (w.mbarriers.state object index).active=some state ∧
      w.mbarriers.selectedPhase waitId+1=state.primary ∧
      (phaseWord counter).toNat%2=w.mbarriers.selectedPhase waitId%2 ∧
      (w.graph e).po waitId operation := by
  obtain ⟨waitId,instruction,eventHere,recordHere,difference,ordered⟩:=
    compute_successful_acquire_wait_before_issue p profile initial e w admitted complete thread start counter
      entry snapshot run pc running operation operationHere
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers waitId
    (successfulAcquireRecord p thread counter) recordHere
  have transition:=constraints.mbarriers.transition object index waitId
    (successfulAcquireRecord p thread counter) position recordHere
  change (w.mbarriers.state object index).apply (w.mbarriers.selectedPhase waitId)
    (.wait ⟨.primary,.parity (phaseWord counter),true,none⟩)=
      .ok (w.mbarriers.state object (index+1)) at transition
  obtain ⟨state,active,checked,unchanged⟩:=MBarrierLife.apply_wait_state
    (w.mbarriers.state object index) (w.mbarriers.state object (index+1))
    (w.mbarriers.selectedPhase waitId) ⟨.primary,.parity (phaseWord counter),true,none⟩ transition
  have completed:=MBarrierLife.successful_primary_wait_precedes_current
    (w.mbarriers.state object index) state (w.mbarriers.selectedPhase waitId)
    ⟨.primary,.parity (phaseWord counter),true,none⟩ rfl rfl checked
  have parity:=(MBarrierLife.primary_wait_check_result (w.mbarriers.state object index) state
    (w.mbarriers.selectedPhase waitId) ⟨.primary,.parity (phaseWord counter),true,none⟩ rfl checked).1
  have phaseMatch : (phaseWord counter).toNat%2=w.mbarriers.selectedPhase waitId%2 := by
    simpa only [MBarrierWaitRecord.targetParityValid,beq_iff_eq] using parity
  exact ⟨waitId,instruction,object,index,state,eventHere,position,layout,active,completed,phaseMatch,ordered⟩

#print axioms compute_acquire_selects_completed_phase
end HopperMatmulParam
