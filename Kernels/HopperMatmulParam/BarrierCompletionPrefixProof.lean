import Kernels.HopperMatmulParam.BarrierCompletionBudgetProof
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000

def completedPrefixEvents (graph : ExecutionGraph SymbolicByte) (matching : MBarrierMatching)
    (object : PhysicalByte) (boundary : Nat) : Finset Nat :=
  ((matching.history object).take boundary).toFinset.filter
    (fun id=>0 < barrierCompletionBytes graph id)

theorem completed_prefix_event_position
    (graph : ExecutionGraph SymbolicByte) (matching : MBarrierMatching)
    (object : PhysicalByte) (boundary id : Nat)
    (member : id∈completedPrefixEvents graph matching object boundary) :
    ∃ index,index < boundary ∧ ExecutionGraph.mbarrierPosition matching object index id ∧
      0 < barrierCompletionBytes graph id := by
  obtain ⟨inPrefix,positive⟩:=Finset.mem_filter.mp member
  obtain ⟨index,atTake⟩:=List.mem_iff_getElem?.mp (List.mem_toFinset.mp inPrefix)
  have inside:=(List.getElem?_eq_some_iff.mp atTake).1
  simp only [List.length_take] at inside
  have before : index < boundary := by omega
  refine ⟨index,before,?_,positive⟩
  simpa [ExecutionGraph.mbarrierPosition,List.getElem?_take,before] using atTake

theorem barrier_history_completion_bytes_list
    (graph : ExecutionGraph SymbolicByte) (matching : MBarrierMatching)
    (object : PhysicalByte) (boundary : Nat)
    (bound : boundary ≤ (matching.history object).length) :
    barrierHistoryCompletionBytes graph matching object boundary=
      (((matching.history object).take boundary).map (barrierCompletionBytes graph)).sum := by
  revert bound
  induction boundary with
  | zero=>intro bound;rfl
  | succ index ih=>
    intro bound
    have inside : index < (matching.history object).length := by omega
    rw [barrierHistoryCompletionBytes,List.take_add_one,
      List.getElem?_eq_getElem inside]
    simp only [Option.toList_some,List.map_append,List.sum_append,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [ih (by omega)]

theorem completed_prefix_byte_sum
    (graph : ExecutionGraph SymbolicByte) (matching : MBarrierMatching)
    (rules : graph.MBarrierProtocol matching)
    (object : PhysicalByte) (boundary : Nat)
    (bound : boundary ≤ (matching.history object).length) :
    (∑ id∈completedPrefixEvents graph matching object boundary,barrierCompletionBytes graph id)=
      barrierHistoryCompletionBytes graph matching object boundary := by
  rw [completedPrefixEvents,Finset.sum_filter]
  have removeZero : (∑ id∈((matching.history object).take boundary).toFinset,
      if 0 < barrierCompletionBytes graph id then barrierCompletionBytes graph id else 0)=
      ∑ id∈((matching.history object).take boundary).toFinset,barrierCompletionBytes graph id := by
    apply Finset.sum_congr rfl
    intro id member
    split <;> omega
  rw [removeZero,List.sum_toFinset _ ((rules.uniqueHistory object).take)]
  exact (barrier_history_completion_bytes_list graph matching object boundary bound).symm

#print axioms completed_prefix_event_position
#print axioms barrier_history_completion_bytes_list
#print axioms completed_prefix_byte_sum
end HopperMatmulParam
