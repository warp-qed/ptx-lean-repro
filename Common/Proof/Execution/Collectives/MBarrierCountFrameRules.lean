import Common.PTX.MemoryModel.Protocols.MBarrierCounts

namespace PTX.Model
set_option maxHeartbeats 4000000

private theorem countFrame_bind_success {α β : Type} (input : Except MBarrierCountFault α)
    (action : α → Except MBarrierCountFault β) (value : β)
    (h : (input >>= action)=.ok value) :
    ∃ result,input=.ok result ∧ action result=.ok value := by
  cases input with
  | error fault=>cases h
  | ok result=>exact ⟨result,rfl,h⟩

/-- A successful finish either retains the supplied counts or advances one
completed phase. The completion premise is retained in the latter case. -/
theorem MBarrierCounts.finish_cases (state result : MBarrierCounts) (noComplete : Bool)
    (success : state.finish noComplete=.ok result) :
    result=state ∨ (state.complete=true ∧ result=state.advancePhase) := by
  by_cases valid : state.valid
  · cases complete : state.complete
    · left
      have equal : state=result := by simpa [finish,valid,complete] using success
      exact equal.symm
    · cases noComplete
      · right
        have equal : state.advancePhase=result := by simpa [finish,valid,complete] using success
        exact ⟨rfl,equal.symm⟩
      · simp [finish,valid,complete] at success
  · simp [finish,valid] at success

theorem MBarrierCounts.update_data (state result : MBarrierCounts)
    (operation : MBarrierCountUpdate) (success : state.update operation=.ok result) :
    ∃ middle noComplete,state.rawUpdate operation=.ok (middle,noComplete) ∧
      middle.finish noComplete=.ok result := by
  unfold update at success
  obtain ⟨⟨middle,noComplete⟩,raw,finished⟩:=countFrame_bind_success _ _ _ success
  exact ⟨middle,noComplete,raw,finished⟩

theorem MBarrierCounts.raw_arrive_without_drop_data (state middle : MBarrierCounts)
    (count tx : Nat) (noComplete flag : Bool)
    (success : state.rawUpdate (.arrive count false tx noComplete)=.ok (middle,flag)) :
    state.valid ∧ count≤state.pending ∧
      middle={state with pending:=state.pending-count,transactions:=state.transactions+tx} ∧
      flag=noComplete := by
  by_cases valid : state.valid
  · by_cases underflow : count>state.pending
    · simp [rawUpdate,valid,underflow,throw,throwThe,bind,Except.bind] at success
    · by_cases txRange : (tx:Int)>mbarrierTransactionLimit
      · simp [rawUpdate,valid,underflow,txRange,throw,throwThe,bind,Except.bind] at success
      · have equal :
          ({state with pending:=state.pending-count,transactions:=state.transactions+tx},noComplete)=
            (middle,flag) := by
          simpa [rawUpdate,valid,underflow,txRange,pure,Except.pure,bind,Except.bind] using success
        have values:=Prod.mk.inj equal
        exact ⟨valid,by omega,values.1.symm,values.2.symm⟩
  · simp [rawUpdate,valid,throw,throwThe,bind,Except.bind] at success

theorem MBarrierCounts.raw_complete_tx_data (state middle : MBarrierCounts)
    (count : Nat) (flag : Bool)
    (success : state.rawUpdate (.completeTx count)=.ok (middle,flag)) :
    state.valid ∧ middle={state with transactions:=state.transactions-count} ∧ flag=false := by
  by_cases valid : state.valid
  · by_cases countRange : (count:Int)>mbarrierTransactionLimit
    · simp [rawUpdate,valid,countRange,throw,throwThe,bind,Except.bind] at success
    · have equal : ({state with transactions:=state.transactions-count},false)=(middle,flag) := by
        simpa [rawUpdate,valid,countRange,pure,Except.pure,bind,Except.bind] using success
      have values:=Prod.mk.inj equal
      exact ⟨valid,values.1.symm,values.2.symm⟩
  · simp [rawUpdate,valid,throw,throwThe,bind,Except.bind] at success

#print axioms MBarrierCounts.finish_cases
#print axioms MBarrierCounts.update_data
#print axioms MBarrierCounts.raw_arrive_without_drop_data
#print axioms MBarrierCounts.raw_complete_tx_data
end PTX.Model
