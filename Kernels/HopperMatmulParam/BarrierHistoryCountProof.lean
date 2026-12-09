import Kernels.HopperMatmulParam.AllBarrierGraphProof
import Kernels.HopperMatmulParam.BarrierCountProof
import Common.Proof.Execution.Collectives.MBarrierLifeDataRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def barrierArrivalDelta (graph : ExecutionGraph SymbolicByte) (id : Nat) : Nat :=
  match graph.mbarrier? id with
  | some record=>match record.operation with
    | .update (.arrive ..) _=>1
    | _=>0
  | none=>0

/-- Count actual arrive records in the selected opaque-object history,
without assigning a phase to any issue or assuming a program-order count. -/
def barrierHistoryArrivals (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (object : PhysicalByte) : Nat → Nat
  | 0=>0
  | index+1=>barrierHistoryArrivals graph matching object index+
      match (matching.history object)[index]? with
      | some id=>barrierArrivalDelta graph id
      | none=>0

def BarrierHistoryCountInvariant (arrivals : Nat) (life : MBarrierLife) : Prop :=
  match life.active with
  | none=>arrivals=0
  | some state=>BarrierCountInvariant arrivals state

/-- The actual same-graph protocol preserves the count balance for every
valid history prefix. This is proved from emitted record shapes and original
transitions; it is not an added consistency condition or a precondition. -/
theorem graph_barrier_history_count_invariant (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (complete : e.execution.Complete) (object : PhysicalByte) (index : Nat)
    (bound : index≤(w.mbarriers.history object).length) :
    BarrierHistoryCountInvariant (barrierHistoryArrivals (w.graph e) w.mbarriers object index)
      (w.mbarriers.state object index) := by
  revert bound
  induction index with
  | zero=>
    intro bound
    rw [constraints.mbarriers.initial object]
    rfl
  | succ index ih=>
    intro bound
    let graph:=w.graph e
    let arrivals:=barrierHistoryArrivals graph w.mbarriers object index
    have inside : index<(w.mbarriers.history object).length := by omega
    let id:=(w.mbarriers.history object)[index]'inside
    have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
      List.getElem?_eq_getElem inside
    have lookup:=position
    change (w.mbarriers.history object)[index]?=some id at lookup
    have counted :
        barrierHistoryArrivals graph w.mbarriers object (index+1)=
          arrivals+barrierArrivalDelta graph id := by
      change arrivals+(match (w.mbarriers.history object)[index]? with
        | some entry=>barrierArrivalDelta graph entry
        | none=>0)=_
      rw [lookup]
    have before : BarrierHistoryCountInvariant arrivals (w.mbarriers.state object index) :=
      ih (by omega)
    obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have transition:=constraints.mbarriers.transition object index id record position found
    rcases graph_mbarrier_record_shape p profile initial matrixA matrixB pre e w complete id record found with
      ⟨thread,point,here,shape⟩ | completion
    · cases shape with
      | «initialize» stage producer identity=>
        have delta : barrierArrivalDelta graph id=0 := by simp [barrierArrivalDelta,graph,found]
        obtain ⟨state,active,initialized,nextActive⟩:=MBarrierLife.apply_initialize_data
          _ _ (w.mbarriers.selectedPhase id) .v0 1 transition
        have beforeZero : arrivals=0 := by
          simpa only [BarrierHistoryCountInvariant,active] using before
        have known : MBarrierCounts.initialize .v0 1=.ok ⟨.v0,0,0,1,1,0,false,0⟩ := rfl
        have stateEq:=Except.ok.inj (initialized.symm.trans known)
        rw [BarrierHistoryCountInvariant,nextActive,counted,delta,Nat.add_zero,beforeZero,stateEq]
        exact barrier_count_initial
      | arrive stage producer identity=>
        have delta : barrierArrivalDelta graph id=1 := by simp [barrierArrivalDelta,graph,found]
        obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
          _ _ (w.mbarriers.selectedPhase id) (.arrive 1 false 2304 false) none transition
        have oldCounts : BarrierCountInvariant arrivals state := by
          simpa only [BarrierHistoryCountInvariant,active] using before
        rw [BarrierHistoryCountInvariant,nextActive,counted,delta]
        exact barrier_count_after_arrive arrivals state result oldCounts updated
      | wait counter success=>
        have delta : barrierArrivalDelta graph id=0 := by simp [barrierArrivalDelta,graph,found]
        obtain ⟨state,active,checked,nextEq⟩:=MBarrierLife.apply_wait_state
          _ _ (w.mbarriers.selectedPhase id) _ transition
        rw [nextEq,counted,delta,Nat.add_zero]
        exact before
    · obtain ⟨bytes,operation,semantics,scope⟩:=completion
      have delta : barrierArrivalDelta graph id=0 := by simp [barrierArrivalDelta,graph,found,operation]
      rw [operation] at transition
      obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
        _ _ (w.mbarriers.selectedPhase id) (.completeTx bytes) none transition
      have oldCounts : BarrierCountInvariant arrivals state := by
        simpa only [BarrierHistoryCountInvariant,active] using before
      rw [BarrierHistoryCountInvariant,nextActive,counted,delta,Nat.add_zero]
      exact barrier_count_after_complete_tx arrivals bytes state result oldCounts updated

#print axioms graph_barrier_history_count_invariant
end HopperMatmulParam
