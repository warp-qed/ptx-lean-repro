import Kernels.HopperMatmulParam.BarrierPhaseBoundaryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def barrierCompletionBytes (graph : ExecutionGraph SymbolicByte) (id : Nat) : Nat :=
  match graph.mbarrier? id with
  | some record=>match record.operation with
    | .update (.completeTx bytes) _=>bytes
    | _=>0
  | none=>0

def barrierHistoryCompletionBytes (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (object : PhysicalByte) : Nat → Nat
  | 0=>0
  | index+1=>barrierHistoryCompletionBytes graph matching object index+
      match (matching.history object)[index]? with
      | some id=>barrierCompletionBytes graph id
      | none=>0

/-- Actual transaction debits, including legal negative intermediate balances,
are accounted against exactly the arrive.expect_tx events in that history. -/
theorem graph_barrier_history_debit_ledger
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (last : Nat)
    (bound : last ≤ (w.mbarriers.history object).length) :
    barrierHistoryTransactions (w.graph e) w.mbarriers object last+
      (barrierHistoryCompletionBytes (w.graph e) w.mbarriers object last : Int)=
        2304*(barrierHistoryArrivals (w.graph e) w.mbarriers object last : Int) := by
  revert bound
  induction last with
  | zero=> intro bound; rfl
  | succ index ih=>
    intro bound
    have inside : index < (w.mbarriers.history object).length := by omega
    let id:=(w.mbarriers.history object)[index]'inside
    have position : ExecutionGraph.mbarrierPosition w.mbarriers object index id :=
      List.getElem?_eq_getElem inside
    obtain ⟨record,found,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have step : barrierTransactionDelta (w.graph e) id+
        (barrierCompletionBytes (w.graph e) id : Int)=
          2304*(barrierArrivalDelta (w.graph e) id : Int) := by
      rcases graph_mbarrier_record_shape p profile initial a b pre e w complete id record found with
        ⟨thread,point,here,shape⟩ | completion
      · cases shape <;> simp [barrierTransactionDelta,barrierCompletionBytes,
          barrierArrivalDelta,found]
      · obtain ⟨bytes,operation,semantics,scope⟩:=completion
        simp [barrierTransactionDelta,barrierCompletionBytes,
          barrierArrivalDelta,found,operation]
    have old:=ih (by omega)
    change (w.mbarriers.history object)[index]?=some id at position
    simp only [barrierHistoryTransactions,barrierHistoryCompletionBytes,
      barrierHistoryArrivals,position]
    push_cast
    omega

/-- At the actual entry into phase q+1, exactly the q+1 completed phase
budgets have been debited. No nonnegative-balance premise is introduced. -/
theorem graph_completed_boundary_budget
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (phase boundary : Nat)
    (bound : boundary ≤ (w.mbarriers.history object).length)
    (state : MBarrierCounts)
    (active : (w.mbarriers.state object boundary).active=some state)
    (number : state.primary=phase+1) (pending : state.pending=1)
    (transactions : state.transactions=0) :
    barrierHistoryCompletionBytes (w.graph e) w.mbarriers object boundary=
      2304*(phase+1) := by
  have counted:=graph_barrier_history_count_invariant p profile initial a b pre
    e w constraints complete object boundary bound
  have counts : BarrierCountInvariant
      (barrierHistoryArrivals (w.graph e) w.mbarriers object boundary) state := by
    simpa only [BarrierHistoryCountInvariant,active] using counted
  have arrivals : barrierHistoryArrivals (w.graph e) w.mbarriers object boundary=phase+1 := by
    have balance:=counts.2.2.2
    omega
  have transactionInvariant:=graph_barrier_history_transaction_invariant p profile initial a b pre
    e w constraints complete object boundary bound
  have balance : state.transactions=
      barrierHistoryTransactions (w.graph e) w.mbarriers object boundary := by
    simpa only [BarrierHistoryTransactionInvariant,active] using transactionInvariant
  have ledger:=graph_barrier_history_debit_ledger p profile initial a b pre
    e w constraints complete object boundary bound
  rw [←balance,transactions,arrivals] at ledger
  push_cast at ledger
  omega

#print axioms graph_barrier_history_debit_ledger
#print axioms graph_completed_boundary_budget
end HopperMatmulParam
