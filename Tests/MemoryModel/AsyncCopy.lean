import Common.PTX.Semantics.BulkCopy
import Common.PTX.MemoryModel.Protocols.BulkCompletion

namespace PTX.Tests.AsyncCopy
open PTX.Model

/-- An opaque mbarrier is the only sequential state in this test. Ordinary
data memory is still represented by the axiomatic graph, never a heap schedule. -/
def trackedPhase (bytes : Nat) : Except MBarrierCountFault MBarrierCounts := do
  let state ← MBarrierCounts.initialize .v0 1
  let state ← state.update (.expectTx bytes)
  state.update (.arrive 1 false 0 false)

def completeTransfers (sizes : List Nat) : Except MBarrierCountFault MBarrierCounts := do
  let state ← trackedPhase 32
  sizes.foldlM (fun state bytes => state.update (.completeTx bytes)) state

theorem one_of_two_copies_does_not_finish :
    completeTransfers [16] =
      .ok ⟨.v0, 0, 0, 1, 0, 16, false, 0⟩ := by decide

theorem both_copies_finish_and_reset_arrivals :
    completeTransfers [16, 16] =
      .ok ⟨.v0, 1, 1, 1, 1, 0, false, 0⟩ := by decide

theorem copied_bytes_do_not_decrement_arrival_count :
    (MBarrierCounts.mk .v0 0 0 2 2 16 false 0).update (.completeTx 16) =
      .ok ⟨.v0, 0, 0, 2, 2, 0, false, 0⟩ := by decide

def primarySuccess : MBarrierWaitRecord :=
  ⟨.primary, .parity 0, true, none⟩

theorem incomplete_transfer_cannot_satisfy_wait :
    MBarrierLife.initial.checkWait
      ⟨.v0, 0, 0, 1, 0, 16, false, 0⟩ 0 primarySuccess =
      .error .invalidWaitResult := by decide

theorem finished_transfer_can_satisfy_wait :
    MBarrierLife.initial.checkWait
      ⟨.v0, 1, 1, 1, 1, 0, false, 0⟩ 0 primarySuccess =
      .ok () := by decide

theorem wrong_parity_cannot_claim_finished_transfer :
    MBarrierLife.initial.checkWait
      ⟨.v0, 1, 1, 1, 1, 0, false, 0⟩ 1 primarySuccess =
      .error .invalidWaitPhase := by decide

/-- Qualifiers must survive lowering: weak operations cannot acquire an
invented scope, and relaxed operations retain the caller's actual scope. -/
theorem bulk_attributes_preserve_proxy_and_scope (scope : Scope) :
    BulkCopySemantics.weak.attributes.effectiveScope = none ∧
    (BulkCopySemantics.relaxed scope).attributes.effectiveScope = some scope ∧
    BulkCopySemantics.weak.attributes.proxy = .async ∧
    (BulkCopySemantics.relaxed scope).attributes.proxy = .async := by
  exact ⟨rfl, rfl, rfl, rfl⟩


/-- Without .noinc, reservation + asynchronous arrival has zero net effect on
the current pending count, while the next phase's expected count is unchanged. -/
theorem cp_async_arrive_reservation_is_zero_net :
    ((MBarrierCounts.mk .v0 0 0 3 3 0 false 0).update (.expectArrival 1) >>=
      fun state => state.update (.arrive 1 false 0 false)) =
      .ok ⟨.v0, 0, 0, 3, 3, 0, false, 0⟩ := by decide

theorem cp_async_arrive_noinc_uses_initialized_count :
    (MBarrierCounts.mk .v0 0 0 3 3 0 false 0).update (.arrive 1 false 0 false) =
      .ok ⟨.v0, 0, 0, 3, 2, 0, false, 0⟩ := by decide

theorem cp_async_reservation_overflow_is_rejected :
    (MBarrierCounts.mk .v0 0 0 (2^20-1) (2^20-1) 0 false 0).update
      (.expectArrival 1) = .error .invalidCounts := by decide

end PTX.Tests.AsyncCopy
