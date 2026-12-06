import Kernels.HopperMatmulParam.SourceWaitPhaseUniquenessProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A release arrival in phase q precedes any successful primary wait
observing q in the same actual object history. Reversing their order would
require the no-invalidation primary clock to decrease from q+1 to q. -/
theorem graph_arrival_before_successful_wait_matching_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (arrivalIndex waitIndex arrival waitId : Nat)
    (record : MBarrierRecord) (wait : MBarrierWaitRecord) (arrivalState : MBarrierCounts)
    (arrivalPosition : ExecutionGraph.mbarrierPosition w.mbarriers object arrivalIndex arrival)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers object waitIndex waitId)
    (waitHere : (w.graph e).mbarrier? waitId=some record)
    (operation : record.operation=.wait wait) (primary : wait.phaseKind=.primary) (success : wait.success=true)
    (arrivalActive : (w.mbarriers.state object arrivalIndex).active=some arrivalState)
    (samePhase : arrivalState.primary=w.mbarriers.selectedPhase waitId) :
    arrivalIndex<waitIndex := by
  by_contra notBefore
  have ordered : waitIndex ≤ arrivalIndex:=by omega
  have bound : arrivalIndex ≤ (w.mbarriers.history object).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp arrivalPosition).1
  have transition:=constraints.mbarriers.transition object waitIndex waitId record waitPosition waitHere
  rw [operation] at transition
  obtain ⟨waitState,waitActive,checked,next⟩:=MBarrierLife.apply_wait_state _ _ _ wait transition
  have phase:=MBarrierLife.successful_primary_wait_precedes_current
    _ waitState (w.mbarriers.selectedPhase waitId) wait primary success checked
  obtain ⟨after,activeAfter,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial matrixA matrixB pre e w complete)
    object waitIndex arrivalIndex ordered bound waitState waitActive
  have same:=Option.some.inj (activeAfter.symm.trans arrivalActive)
  subst after
  omega

/-- Reconstruct the original scoped mbarrier release/acquire synchronization
once real arrival and successful-wait phases are matched. This adds no new
control edge or admission rule. Scope/strongness is retained explicitly. -/
theorem graph_matching_arrival_successful_wait_synchronizes
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (arrivalIndex waitIndex arrival waitId : Nat)
    (arrivalRecord waitRecord : MBarrierRecord) (wait : MBarrierWaitRecord) (arrivalState : MBarrierCounts)
    (arrivalPosition : ExecutionGraph.mbarrierPosition w.mbarriers object arrivalIndex arrival)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers object waitIndex waitId)
    (arrivalHere : (w.graph e).mbarrier? arrival=some arrivalRecord)
    (waitHere : (w.graph e).mbarrier? waitId=some waitRecord)
    (release : arrivalRecord.hasRelease=true) (acquire : waitRecord.hasAcquire=true)
    (operation : waitRecord.operation=.wait wait) (primary : wait.phaseKind=.primary) (success : wait.success=true)
    (arrivalActive : (w.mbarriers.state object arrivalIndex).active=some arrivalState)
    (samePhase : arrivalState.primary=w.mbarriers.selectedPhase waitId)
    (strong : (w.graph e).strong arrival waitId) :
    (w.graph e).mbarrierPhaseSW w.mbarriers arrival waitId := by
  have before:=graph_arrival_before_successful_wait_matching_phase p profile initial matrixA matrixB pre e w constraints complete
    object arrivalIndex waitIndex arrival waitId waitRecord wait arrivalState arrivalPosition waitPosition
      waitHere operation primary success arrivalActive samePhase
  have arrivalEpoch:=graph_mbarrier_history_epoch_zero p profile initial matrixA matrixB pre e w constraints complete
    object arrivalIndex (Nat.le_of_lt (List.getElem?_eq_some_iff.mp arrivalPosition).1)
  have waitEpoch:=graph_mbarrier_history_epoch_zero p profile initial matrixA matrixB pre e w constraints complete
    object waitIndex (Nat.le_of_lt (List.getElem?_eq_some_iff.mp waitPosition).1)
  exact ⟨object,arrivalIndex,waitIndex,arrivalRecord,waitRecord,wait,arrivalState,
    arrivalPosition,waitPosition,before,arrivalHere,waitHere,release,acquire,operation,
    arrivalActive,arrivalEpoch.trans waitEpoch.symm,Or.inl ⟨primary,samePhase.symm⟩,strong⟩

#print axioms graph_arrival_before_successful_wait_matching_phase
#print axioms graph_matching_arrival_successful_wait_synchronizes
end HopperMatmulParam
