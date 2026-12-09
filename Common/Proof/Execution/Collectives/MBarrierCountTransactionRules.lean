import Common.Proof.Execution.Collectives.MBarrierCountFrameRules
namespace PTX.Model
set_option maxHeartbeats 4000000

/-- Phase advancement resets only an already zero transaction balance.
Negative outstanding balances, permitted before expect_tx, are preserved. -/
theorem MBarrierCounts.finish_transactions_frame (state result : MBarrierCounts)
    (noComplete : Bool) (success : state.finish noComplete=.ok result) :
    result.transactions=state.transactions := by
  rcases MBarrierCounts.finish_cases state result noComplete success with kept | ⟨complete,advanced⟩
  · rw [kept]
  · rw [advanced]
    exact ((MBarrierCounts.complete_iff state).mp complete).2.symm

theorem MBarrierCounts.arrive_transactions (state result : MBarrierCounts)
    (count tx : Nat) (noComplete : Bool)
    (success : state.update (.arrive count false tx noComplete)=.ok result) :
    result.transactions=state.transactions+tx := by
  obtain ⟨middle,flag,raw,finished⟩:=MBarrierCounts.update_data state result _ success
  obtain ⟨valid,pending,middleEq,flagEq⟩:=
    MBarrierCounts.raw_arrive_without_drop_data state middle count tx noComplete flag raw
  have frame:=MBarrierCounts.finish_transactions_frame middle result flag finished
  rw [middleEq] at frame
  exact frame

theorem MBarrierCounts.complete_tx_transactions (state result : MBarrierCounts)
    (bytes : Nat) (success : state.update (.completeTx bytes)=.ok result) :
    result.transactions=state.transactions-bytes := by
  obtain ⟨middle,flag,raw,finished⟩:=MBarrierCounts.update_data state result _ success
  obtain ⟨valid,middleEq,flagEq⟩:=MBarrierCounts.raw_complete_tx_data state middle bytes flag raw
  have frame:=MBarrierCounts.finish_transactions_frame middle result flag finished
  rw [middleEq] at frame
  exact frame

#print axioms MBarrierCounts.finish_transactions_frame
#print axioms MBarrierCounts.arrive_transactions
#print axioms MBarrierCounts.complete_tx_transactions
end PTX.Model
