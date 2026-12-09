import Kernels.HopperMatmulParam.AllBarrierGraphProof
import Common.Proof.Execution.Collectives.MBarrierLifeFrameRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every state actually constrained by this object's history has the initial
epoch. The bound matters: witness states after the history are unconstrained
and are not included. This uses the same graph and matching witness. -/
theorem graph_mbarrier_history_epoch_zero (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (complete : e.execution.Complete) (object : PhysicalByte) (index : Nat)
    (bound : index≤(w.mbarriers.history object).length) :
    (w.mbarriers.state object index).epoch=0 := by
  revert bound
  induction index with
  | zero=>
    intro bound
    rw [constraints.mbarriers.initial object]
    rfl
  | succ index ih=>
    intro bound
    have inside : index<(w.mbarriers.history object).length := by omega
    let id := (w.mbarriers.history object)[index]'inside
    have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
      List.getElem?_eq_getElem inside
    obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have transition:=constraints.mbarriers.transition object index id record position found
    have unchanged:=MBarrierLife.apply_epoch_of_no_invalidation
      (w.mbarriers.state object index) (w.mbarriers.state object (index+1))
      (w.mbarriers.selectedPhase id) record.operation
      (graph_mbarrier_no_invalidation p profile initial matrixA matrixB pre e w complete id record found) transition
    exact unchanged.trans (ih (by omega))

#print axioms graph_mbarrier_history_epoch_zero
end HopperMatmulParam
