import Common.Proof.Execution.Collectives.MBarrierCountTransactionRules
import Kernels.HopperMatmulParam.BarrierHistoryCountProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def barrierTransactionDelta (graph : ExecutionGraph SymbolicByte) (id : Nat) : Int :=
  match graph.mbarrier? id with
  | some record=>match record.operation with
    | .update (.arrive _ _ tx _) _=>tx
    | .update (.completeTx bytes) _=>-(bytes:Int)
    | _=>0
  | none=>0

/-- Signed transaction accounting on actual opaque-object history prefixes.
It preserves legal complete-before-expect negative balances. -/
def barrierHistoryTransactions (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (object : PhysicalByte) : Nat → Int
  | 0=>0
  | index+1=>barrierHistoryTransactions graph matching object index+
      match (matching.history object)[index]? with
      | some id=>barrierTransactionDelta graph id
      | none=>0

def BarrierHistoryTransactionInvariant (balance : Int) (life : MBarrierLife) : Prop :=
  match life.active with
  | none=>balance=0
  | some state=>state.transactions=balance

/-- Every actual history prefix has precisely the signed sum of its emitted
arrive.expect_tx and complete_tx counts. This derives a proof invariant;
no ownership phase, copy order, or expected total is added to Consistent. -/
theorem graph_barrier_history_transaction_invariant
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8)
    (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (index : Nat)
    (bound : index≤(w.mbarriers.history object).length) :
    BarrierHistoryTransactionInvariant
      (barrierHistoryTransactions (w.graph e) w.mbarriers object index)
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
    let balance:=barrierHistoryTransactions graph w.mbarriers object index
    have inside : index<(w.mbarriers.history object).length := by omega
    let id:=(w.mbarriers.history object)[index]'inside
    have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
      List.getElem?_eq_getElem inside
    have lookup:=position
    change (w.mbarriers.history object)[index]?=some id at lookup
    have counted : barrierHistoryTransactions graph w.mbarriers object (index+1)=
        balance+barrierTransactionDelta graph id := by
      change balance+(match (w.mbarriers.history object)[index]? with
        | some entry=>barrierTransactionDelta graph entry | none=>0)=_
      rw [lookup]
    have before : BarrierHistoryTransactionInvariant balance (w.mbarriers.state object index):=
      ih (by omega)
    obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have transition:=constraints.mbarriers.transition object index id record position found
    rcases graph_mbarrier_record_shape p profile initial matrixA matrixB pre e w complete id record found with
      ⟨thread,point,here,shape⟩ | completion
    · cases shape with
      | «initialize» stage producer identity=>
        have delta : barrierTransactionDelta graph id=0 := by
          simp [barrierTransactionDelta,graph,found]
        obtain ⟨state,active,initialized,nextActive⟩:=MBarrierLife.apply_initialize_data
          _ _ (w.mbarriers.selectedPhase id) .v0 1 transition
        have beforeZero : balance=0 := by
          simpa only [BarrierHistoryTransactionInvariant,active] using before
        have known : MBarrierCounts.initialize .v0 1=.ok ⟨.v0,0,0,1,1,0,false,0⟩:=rfl
        have stateEq:=Except.ok.inj (initialized.symm.trans known)
        rw [BarrierHistoryTransactionInvariant,nextActive,counted,delta,beforeZero,stateEq]
        rfl
      | arrive stage producer identity=>
        have delta : barrierTransactionDelta graph id=2304 := by
          simp [barrierTransactionDelta,graph,found]
        obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
          _ _ (w.mbarriers.selectedPhase id) (.arrive 1 false 2304 false) none transition
        have old : state.transactions=balance := by
          simpa only [BarrierHistoryTransactionInvariant,active] using before
        rw [BarrierHistoryTransactionInvariant,nextActive,counted,delta]
        exact (MBarrierCounts.arrive_transactions state result 1 2304 false updated).trans
          (by rw [old];omega)
      | wait counter success=>
        have delta : barrierTransactionDelta graph id=0 := by
          simp [barrierTransactionDelta,graph,found]
        obtain ⟨state,active,checked,nextEq⟩:=MBarrierLife.apply_wait_state
          _ _ (w.mbarriers.selectedPhase id) _ transition
        rw [nextEq,counted,delta,Int.add_zero]
        exact before
    · obtain ⟨bytes,operation,semantics,scope⟩:=completion
      have delta : barrierTransactionDelta graph id=-(bytes:Int) := by
        simp [barrierTransactionDelta,graph,found,operation]
      rw [operation] at transition
      obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data
        _ _ (w.mbarriers.selectedPhase id) (.completeTx bytes) none transition
      have old : state.transactions=balance := by
        simpa only [BarrierHistoryTransactionInvariant,active] using before
      rw [BarrierHistoryTransactionInvariant,nextActive,counted,delta]
      exact (MBarrierCounts.complete_tx_transactions state result bytes updated).trans
        (by rw [old,sub_eq_add_neg])

#print axioms graph_barrier_history_transaction_invariant
end HopperMatmulParam
