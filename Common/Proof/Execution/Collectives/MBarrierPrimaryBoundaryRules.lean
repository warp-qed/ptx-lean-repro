import Common.Proof.Execution.Collectives.MBarrierPhaseOrderRules
namespace PTX.Model
set_option maxHeartbeats 4000000

/-- A successful count update either retains the primary phase or advances
exactly one completed phase. Only the latter resets transactions and restores
the expected arrival count; no nonnegative transaction premise is used. -/
theorem MBarrierCounts.update_primary_cases
    (state result : MBarrierCounts) (operation : MBarrierCountUpdate)
    (success : state.update operation=.ok result) :
    result.primary=state.primary ∨
      (result.primary=state.primary+1 ∧ result.transactions=0 ∧
        result.pending=result.expected) := by
  obtain ⟨middle,flag,raw,finished⟩:=MBarrierCounts.update_data state result operation success
  have frame:=MBarrierCounts.raw_update_primary_frame state middle operation flag raw
  rcases MBarrierCounts.finish_cases middle result flag finished with kept | ⟨complete,advanced⟩
  · exact Or.inl (by rw [kept];exact frame)
  · right
    rw [advanced]
    refine ⟨?_,rfl,rfl⟩
    change middle.primary+1=state.primary+1
    rw [frame]

#print axioms MBarrierCounts.update_primary_cases
end PTX.Model
