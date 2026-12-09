import Common.Proof.Execution.Collectives.MBarrierCountFrameRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000

/-- Exact counter balance for this kernel's expected-arrival count of one.
A is the number of arrive instructions in the actual object-history prefix.
This predicate is a proof invariant, not a candidate constraint. -/
def BarrierCountInvariant (arrivals : Nat) (state : MBarrierCounts) : Prop :=
  state.layout=.v0 ∧ state.expected=1 ∧ state.pending≤1 ∧
    state.primary+1=arrivals+state.pending

theorem barrier_count_initial :
    BarrierCountInvariant 0 ⟨.v0,0,0,1,1,0,false,0⟩ := by
  unfold BarrierCountInvariant
  decide

theorem barrier_count_after_arrive (arrivals : Nat) (state result : MBarrierCounts)
    (invariant : BarrierCountInvariant arrivals state)
    (success : state.update (.arrive 1 false 2304 false)=.ok result) :
    BarrierCountInvariant (arrivals+1) result := by
  obtain ⟨layout,expected,bound,balance⟩:=invariant
  obtain ⟨middle,flag,raw,finished⟩:=MBarrierCounts.update_data state result _ success
  obtain ⟨valid,pending,middleEq,flagEq⟩:=
    MBarrierCounts.raw_arrive_without_drop_data state middle 1 2304 false flag raw
  subst middle
  subst flag
  rcases MBarrierCounts.finish_cases _ result false finished with kept | ⟨complete,advanced⟩
  · rw [kept]
    refine ⟨layout,expected,?_,?_⟩
    · change state.pending-1≤1
      omega
    · change state.primary+1=(arrivals+1)+(state.pending-1)
      omega
  · rw [advanced]
    refine ⟨layout,expected,?_,?_⟩
    · change state.expected≤1
      omega
    · change (state.primary+1)+1=(arrivals+1)+state.expected
      omega

theorem barrier_count_after_complete_tx (arrivals bytes : Nat) (state result : MBarrierCounts)
    (invariant : BarrierCountInvariant arrivals state)
    (success : state.update (.completeTx bytes)=.ok result) :
    BarrierCountInvariant arrivals result := by
  obtain ⟨layout,expected,bound,balance⟩:=invariant
  obtain ⟨middle,flag,raw,finished⟩:=MBarrierCounts.update_data state result _ success
  obtain ⟨valid,middleEq,flagEq⟩:=MBarrierCounts.raw_complete_tx_data state middle bytes flag raw
  subst middle
  subst flag
  rcases MBarrierCounts.finish_cases _ result false finished with kept | ⟨complete,advanced⟩
  · rw [kept]
    exact ⟨layout,expected,bound,balance⟩
  · have zero:=((MBarrierCounts.complete_iff _).mp complete).1
    change state.pending=0 at zero
    rw [advanced]
    refine ⟨layout,expected,?_,?_⟩
    · change state.expected≤1
      omega
    · change (state.primary+1)+1=arrivals+state.expected
      omega

#print axioms barrier_count_initial
#print axioms barrier_count_after_arrive
#print axioms barrier_count_after_complete_tx
end HopperMatmulParam
