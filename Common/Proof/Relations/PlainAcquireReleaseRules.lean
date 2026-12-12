import Common.Proof.Relations.PlainCausalityRules

namespace PTX.Model.ExecutionGraph
set_option autoImplicit false

/-- Actual ordinary memory/start/exit/boundary events can contain release
and acquire accesses. Their extra copy-aware SW branch reduces to the SAME
ordinary pattern, without assuming that release events are absent. -/
theorem PlainEvents.copy_acquire_release_iff (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (matching : MBarrierMatching) (first last : Nat) :
    g.copyAwareAcquireReleaseSW matching first last ↔ g.acquireReleaseSW first last := by
  constructor
  · rintro ⟨write, read, release, acquire, observed, strong⟩
    have ordinaryRelease : g.ordinaryReleasePattern first write := by
      rcases release with ordinary | asynchronous
      · exact ordinary
      · exact False.elim (PlainEvents.no_async_release g plain first write asynchronous)
    have ordinaryAcquire : g.ordinaryAcquirePattern read last := by
      rcases acquire with ordinary | asynchronous
      · exact ordinary
      · obtain ⟨issue, wait, event, _, completion, _⟩ := asynchronous
        exact False.elim (PlainEvents.no_async_effect g plain issue read completion.1)
    exact ⟨write, read, ordinaryRelease, ordinaryAcquire, observed, strong⟩
  · rintro ⟨write, read, release, acquire, observed, strong⟩
    exact ⟨write, read, Or.inl release, Or.inl acquire, observed, strong⟩

theorem PlainEvents.copy_order_iff_ordinary (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (first last : Nat) :
    g.copyAwareOrder barriers matching first last ↔ g.ordinarySW barriers first last := by
  constructor
  · rintro (ordinary | release | phase | issue | copy | group)
    · exact ordinary
    · exact Or.inr (Or.inr (Or.inl
        ((PlainEvents.copy_acquire_release_iff g plain matching first last).mp release)))
    · obtain ⟨object, arrive, wait, ar, wr, waiting, state, _, _, _, found, _⟩ := phase
      rw [PlainEvents.no_mbarrier g plain] at found
      cases found
    · exact False.elim (PlainEvents.no_async_effect g plain first last issue.1)
    · obtain ⟨id, point, record, read, write, found, _⟩ := copy
      rw [PlainEvents.no_asyncIssue g plain] at found
      cases found
    · obtain ⟨id, point, record, operation, _, _, found, _⟩ := group
      rw [PlainEvents.no_asyncWait g plain] at found
      cases found
  · exact Or.inl

/-- Exact projection of the integrated base to the ordinary base on these
actual events. Ordinary release/acquire communication and SC edges remain. -/
theorem PlainEvents.integrated_base_eq_ordinary (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    g.wgmmaAwareBaseCausality barriers matching = g.ordinaryBaseCausality barriers := by
  have copyEq : g.copyAwareBaseCausality barriers matching = g.ordinaryBaseCausality barriers := by
    funext first last
    apply propext
    unfold copyAwareBaseCausality ordinaryBaseCausality
    have orderEq : g.copyAwareOrder barriers matching = g.ordinarySW barriers := by
      funext x y
      exact propext (PlainEvents.copy_order_iff_ordinary g plain barriers matching x y)
    rw [orderEq]
  funext first last
  apply propext
  constructor
  · intro path
    apply Rel.tc_of_transitive (g.ordinary_base_transitive barriers)
    apply Rel.tc_mono (s := g.ordinaryBaseCausality barriers) _ path
    intro x y edge
    rcases edge with ordinary | proxy
    · exact copyEq ▸ ordinary
    · exact False.elim (PlainEvents.no_wgmma_proxy_order g plain x y proxy)
  · exact fun path => g.copy_aware_base_subset_wgmma_base barriers matching
      (g.ordinary_base_subset_copy_aware_base barriers matching path)

/-- Final byte cause is compared directly; it is NEVER transitively closed.
Actual absence of completion records justifies removing those alternatives. -/
theorem PlainEvents.integrated_cause_eq_ordinary (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (barriers : BarrierMatching) (matching : MBarrierMatching) :
    g.wgmmaAwareCause barriers matching = g.ordinaryCause barriers := by
  funext byte first last
  apply propext
  rw [g.wgmmaAwareCause_iff_without_completions barriers matching
    (PlainEvents.no_mbarrier g plain) (PlainEvents.no_asyncWait g plain)]
  rw [PlainEvents.integrated_base_eq_ordinary g plain barriers matching]
  rfl

/-- Real RF/Observation communication bounds the actual ordinary pattern.
No noRelease assumption is used and no thread receives a predefined role. -/
theorem acquire_release_forward_of_communication (g : ExecutionGraph SymbolicByte)
    (poForward : ∀ x y, g.po x y → x < y)
    (rfForward : ∀ byte x y, g.rf byte (.event x) y → x < y)
    (first last : Nat) (synchronized : g.acquireReleaseSW first last) : first < last := by
  obtain ⟨write, read, release, acquire, observed, _⟩ := synchronized
  have left : first ≤ write := by
    rcases release with ⟨same, _⟩ | ⟨ordered, _⟩
    · omega
    · exact Nat.le_of_lt (poForward first write ordered)
  have right : read ≤ last := by
    rcases acquire with ⟨same, _⟩ | ⟨ordered, _⟩
    · omega
    · exact Nat.le_of_lt (poForward read last ordered)
  have middle := observation_forward_of_rf_forward g rfForward write read observed
  omega

/-- This bound is for constructing a concrete legal witness; event-number
order is NOT imposed on arbitrary runtime candidates or added to Consistent. -/
theorem PlainEvents.base_forward_with_communication (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (poForward : ∀ x y, g.po x y → x < y)
    (scForward : ∀ x y, g.sc x y → x < y)
    (completionForward : ∀ x y, g.completionSW x y → x < y)
    (rfForward : ∀ byte x y, g.rf byte (.event x) y → x < y) :
    ∀ x y, g.wgmmaAwareBaseCausality barriers matching x y → x < y := by
  rw [PlainEvents.integrated_base_eq_ordinary g plain barriers matching]
  intro first last path
  apply Rel.tc_of_transitive (r := fun x y : Nat => x < y) (fun {_ _ _} a b => Nat.lt_trans a b)
  apply Rel.tc_mono (s := fun x y : Nat => x < y) _ path
  intro x y edge
  rcases edge with ordered | sc | barrier | released | completed
  · exact poForward x y ordered
  · exact scForward x y sc
  · obtain ⟨a, b, p, q, ua, ub, found, _, _, _, kind, _⟩ := barrier
    have impossible := plain x a found
    simp only [PlainEvent, kind] at impossible
    exact False.elim impossible.2
  · exact acquire_release_forward_of_communication g poForward rfForward x y released
  · exact completionForward x y completed

theorem PlainEvents.cause_forward_with_communication (g : ExecutionGraph SymbolicByte)
    (plain : g.PlainEvents) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (poForward : ∀ x y, g.po x y → x < y)
    (scForward : ∀ x y, g.sc x y → x < y)
    (completionForward : ∀ x y, g.completionSW x y → x < y)
    (rfForward : ∀ byte x y, g.rf byte (.event x) y → x < y) :
    ∀ byte x y, g.wgmmaAwareCause barriers matching byte x y → x < y := by
  have bounded := PlainEvents.base_forward_with_communication g plain barriers matching
    poForward scForward completionForward rfForward
  intro byte first last edge
  have original := (g.wgmmaAwareCause_iff_without_completions barriers matching
    (PlainEvents.no_mbarrier g plain) (PlainEvents.no_asyncWait g plain) byte first last).mp edge
  rcases original with proxy | ⟨middle, observed, proxy⟩
  · exact PlainEvents.proxy_base_forward g plain _ bounded completionForward byte first last proxy
  · exact Nat.lt_trans (observation_forward_of_rf_forward g rfForward first middle observed)
      (PlainEvents.proxy_base_forward g plain _ bounded completionForward byte middle last proxy)

#print axioms PlainEvents.copy_acquire_release_iff
#print axioms PlainEvents.copy_order_iff_ordinary
#print axioms PlainEvents.integrated_base_eq_ordinary
#print axioms PlainEvents.integrated_cause_eq_ordinary
#print axioms acquire_release_forward_of_communication
#print axioms PlainEvents.base_forward_with_communication
#print axioms PlainEvents.cause_forward_with_communication
end PTX.Model.ExecutionGraph
