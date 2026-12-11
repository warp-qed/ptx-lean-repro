import Common.Proof.Execution.Collectives.MBarrierCountTransactionRules
import Common.Proof.Execution.Collectives.MBarrierPrimaryBoundaryRules
namespace PTX.Model
set_option maxHeartbeats 4000000

theorem MBarrierCounts.arrive_positive_primary_frame (initial result : MBarrierCounts)
    (budget : Nat) (zero : initial.transactions=0) (positive : 0<budget)
    (success : initial.update (.arrive 1 false budget false)=.ok result) :
    result.primary=initial.primary := by
  have transactions:=MBarrierCounts.arrive_transactions initial result 1 budget false success
  rcases MBarrierCounts.update_primary_cases initial result _ success with same | increased
  · exact same
  · have cleared:=increased.2.1
    omega

/-- One positive transaction budget and one completion must balance if the
original count transitions reach a later primary phase. BOTH actual orders
are retained;negative balances before expect_tx remain permitted. -/
theorem MBarrierCounts.single_transfer_budget (initial first second : MBarrierCounts)
    (budget bytes : Nat) (positive : 0<budget)
    (initialPrimary : initial.primary=0) (initialPending : initial.pending=1)
    (initialTransactions : initial.transactions=0)
    (updates :
      (initial.update (.arrive 1 false budget false)=.ok first ∧
        first.update (.completeTx bytes)=.ok second) ∨
      (initial.update (.completeTx bytes)=.ok first ∧
        first.update (.arrive 1 false budget false)=.ok second))
    (advanced : 0<second.primary) : budget=bytes := by
  rcases updates with ⟨arrival,completion⟩ | ⟨completion,arrival⟩
  · have firstTransactions:=MBarrierCounts.arrive_transactions initial first 1 budget false arrival
    have secondTransactions:=MBarrierCounts.complete_tx_transactions first second bytes completion
    have firstPrimary : first.primary=0 := by
      rcases MBarrierCounts.update_primary_cases initial first _ arrival with same | increased
      · omega
      · have zero:=increased.2.1
        omega
    have zero : second.transactions=0 := by
      rcases MBarrierCounts.update_primary_cases first second _ completion with same | increased
      · omega
      · exact increased.2.1
    omega
  · have firstTransactions:=MBarrierCounts.complete_tx_transactions initial first bytes completion
    have secondTransactions:=MBarrierCounts.arrive_transactions first second 1 budget false arrival
    have firstPrimary : first.primary=0 := by
      obtain ⟨middle,flag,raw,finished⟩:=MBarrierCounts.update_data initial first _ completion
      obtain ⟨_,middleEq,_⟩:=MBarrierCounts.raw_complete_tx_data initial middle bytes flag raw
      rcases MBarrierCounts.finish_cases middle first flag finished with same | ⟨complete,same⟩
      · rw [same,middleEq]
        exact initialPrimary
      · have empty:=(MBarrierCounts.complete_iff middle).mp complete
        rw [middleEq] at empty
        simp only at empty
        omega
    have zero : second.transactions=0 := by
      rcases MBarrierCounts.update_primary_cases first second _ arrival with same | increased
      · omega
      · exact increased.2.1
    omega

#print axioms MBarrierCounts.arrive_positive_primary_frame
#print axioms MBarrierCounts.single_transfer_budget
end PTX.Model
