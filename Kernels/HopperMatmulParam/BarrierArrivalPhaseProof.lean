import Kernels.HopperMatmulParam.BarrierHistoryCountProof
import Kernels.HopperMatmulParam.BarrierLifetimeProof
import Kernels.HopperMatmulParam.ComputeAcquirePhaseProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- An actual producer arrival consumes the single pending arrival.
Its primary phase is exactly the number of earlier arrivals in this object's
serialized history. This is derived from the original transition, not chosen
by the phase witness and not assumed as a new protocol condition. -/
theorem graph_barrier_arrival_phase_is_history_ordinal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).mbarrier? id=some record)
    (arrival : record.operation=.update (.arrive 1 false 2304 false) none) :
    ∃ state : MBarrierCounts,
      (w.mbarriers.state object index).active=some state ∧
      state.pending=1 ∧
      state.primary=barrierHistoryArrivals (w.graph e) w.mbarriers object index ∧
      (w.mbarriers.state object index).epoch=0 := by
  have inside : index<(w.mbarriers.history object).length :=
    (List.getElem?_eq_some_iff.mp position).1
  have transition:=constraints.mbarriers.transition object index id record position found
  rw [arrival] at transition
  obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
    _ _ (w.mbarriers.selectedPhase id) (.arrive 1 false 2304 false) none transition
  obtain ⟨middle,flag,raw,finished⟩:=MBarrierCounts.update_data state result _ updated
  have atLeastOne:=(MBarrierCounts.raw_arrive_without_drop_data
    state middle 1 2304 false flag raw).2.1
  have invariant:=graph_barrier_history_count_invariant
    p profile initial matrixA matrixB pre e w constraints complete object index (by omega)
  have counts : BarrierCountInvariant
      (barrierHistoryArrivals (w.graph e) w.mbarriers object index) state := by
    simpa only [BarrierHistoryCountInvariant,active] using invariant
  obtain ⟨layout,expected,bound,balance⟩:=counts
  have pending : state.pending=1 := by omega
  refine ⟨state,active,pending,?_,?_⟩
  · omega
  · exact graph_mbarrier_history_epoch_zero
      p profile initial matrixA matrixB pre e w constraints complete object index (by omega)

/-- A successful primary wait may already have one arrival for the next
phase in its history. It is unsound to identify its phase with arrivals-1
without accounting for pending. The original rules give this exact balance. -/
theorem graph_barrier_successful_wait_arrival_balance
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (wait : MBarrierWaitRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).mbarrier? id=some record)
    (operation : record.operation=.wait wait)
    (primary : wait.phaseKind=.primary) (success : wait.success=true) :
    ∃ state : MBarrierCounts,
      (w.mbarriers.state object index).active=some state ∧
      state.pending≤1 ∧
      w.mbarriers.selectedPhase id+1=state.primary ∧
      w.mbarriers.selectedPhase id+2=
        barrierHistoryArrivals (w.graph e) w.mbarriers object index+state.pending ∧
      (barrierHistoryArrivals (w.graph e) w.mbarriers object index=
          w.mbarriers.selectedPhase id+1 ∨
        barrierHistoryArrivals (w.graph e) w.mbarriers object index=
          w.mbarriers.selectedPhase id+2) := by
  have inside : index<(w.mbarriers.history object).length :=
    (List.getElem?_eq_some_iff.mp position).1
  have transition:=constraints.mbarriers.transition object index id record position found
  rw [operation] at transition
  obtain ⟨state,active,checked,nextEq⟩:=MBarrierLife.apply_wait_state
    _ _ (w.mbarriers.selectedPhase id) wait transition
  have completed:=MBarrierLife.successful_primary_wait_precedes_current
    _ state (w.mbarriers.selectedPhase id) wait primary success checked
  have invariant:=graph_barrier_history_count_invariant
    p profile initial matrixA matrixB pre e w constraints complete object index (by omega)
  have counts : BarrierCountInvariant
      (barrierHistoryArrivals (w.graph e) w.mbarriers object index) state := by
    simpa only [BarrierHistoryCountInvariant,active] using invariant
  obtain ⟨layout,expected,bound,balance⟩:=counts
  refine ⟨state,active,bound,completed,?_,?_⟩ <;> omega

#print axioms graph_barrier_arrival_phase_is_history_ordinal
#print axioms graph_barrier_successful_wait_arrival_balance
end HopperMatmulParam
