import Kernels.HopperMatmulParam.JointSourceGenerationPhaseProof
import Kernels.HopperMatmulParam.BarrierWaitOrderProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A successful primary wait that is BC-before a later active history
entry has completed a phase strictly below that entry's current primary.
This uses original mbarrierSerialization and actual no-invalidation. -/
theorem graph_successful_wait_before_active_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (waitIndex laterIndex waitId laterId : Nat)
    (record : MBarrierRecord) (wait : MBarrierWaitRecord) (laterState : MBarrierCounts)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers object waitIndex waitId)
    (laterPosition : ExecutionGraph.mbarrierPosition w.mbarriers object laterIndex laterId)
    (waitHere : (w.graph e).mbarrier? waitId=some record)
    (operation : record.operation=.wait wait) (primary : wait.phaseKind=.primary)
    (success : wait.success=true)
    (laterActive : (w.mbarriers.state object laterIndex).active=some laterState)
    (before : w.base e waitId laterId) :
    w.mbarriers.selectedPhase waitId+1 ≤ laterState.primary := by
  have ordered:=constraints.mbarrierSerialization object waitIndex laterIndex waitId laterId
    waitPosition laterPosition before
  have bound : laterIndex ≤ (w.mbarriers.history object).length :=
    Nat.le_of_lt (List.getElem?_eq_some_iff.mp laterPosition).1
  have transition:=constraints.mbarriers.transition object waitIndex waitId record waitPosition waitHere
  rw [operation] at transition
  obtain ⟨state,active,checked,next⟩:=MBarrierLife.apply_wait_state _ _ _ wait transition
  have phase:=MBarrierLife.successful_primary_wait_precedes_current
    _ state (w.mbarriers.selectedPhase waitId) wait primary success checked
  obtain ⟨after,activeAfter,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial matrixA matrixB pre e w complete)
    object waitIndex laterIndex (by omega) bound state active
  have same:=Option.some.inj (activeAfter.symm.trans laterActive)
  subst after
  omega

#print axioms graph_successful_wait_before_active_phase
end HopperMatmulParam
