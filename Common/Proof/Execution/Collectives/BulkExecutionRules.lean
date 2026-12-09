
import Common.PTX.Semantics.BulkCopy
namespace PTX.Model.MachineState
private theorem except_error_bind {α β : Type} (fault : MachineFault)
    (f : α → Except MachineFault β) :
    (Except.error fault >>= f) = .error fault := rfl
private theorem except_throw {α : Type} (fault : MachineFault) :
    (throw fault : Except MachineFault α) = .error fault := rfl
private theorem except_bind_success {α β : Type} (x : Except MachineFault α)
    (f : α → Except MachineFault β) (b : β) (h : (x >>= f) = .ok b) :
    ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with
  | error fault => cases h
  | ok a => exact ⟨a,rfl,h⟩

/-- Successful outgoing copies preserve actual chunk provenance and use the
bulk-group mechanism; no mbarrier completion is invented. -/
theorem evalBulkCopy_outgoing_event_provenance
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction)
    (hroute : spec.route = .ctaToGlobal)
    (h : s.evalBulkCopy geometry thread environment oracle spec = .ok next) :
    ∃ size source destination effects query,
      s.uint32Operand geometry thread spec.size = .ok size ∧
      s.bulkCopyChunks geometry thread environment oracle spec source destination
        (size / 16) = .ok (query,effects) ∧
      next.events = s.events ++
        [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
          .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,0⟩,.group .bulkCopy⟩⟩] ++
        effects ∧ next.query = query := by
  classical
  unfold evalBulkCopy at h
  simp only [hroute] at h
  repeat' first
    | contradiction
    | simp only [except_error_bind,except_throw,beq_self_eq_true,
        ↓reduceIte] at h
    | obtain ⟨value,hvalue,h⟩ := except_bind_success _ _ _ h
    | split at h
  all_goals
    simp only [pure,Except.pure,Except.ok.injEq] at hvalue
    cases hvalue
    cases h
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    rotate_left 5
    · assumption
    · assumption
    · simp only [MachineState.advance,List.append_nil]
    · rfl

/-- Successful incoming copies emit their own complete-tx with exactly the
validated transfer byte count, using the same data issue identity. -/
theorem evalBulkCopy_incoming_event_provenance
    (s next : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction)
    (hroute : spec.route ≠ .ctaToGlobal)
    (h : s.evalBulkCopy geometry thread environment oracle spec = .ok next) :
    ∃ size source destination effects barrier query,
      s.uint32Operand geometry thread spec.size = .ok size ∧
      s.bulkCopyChunks geometry thread environment oracle spec source destination
        (size / 16) = .ok (query,effects) ∧
      next.events = s.events ++
        [⟨.program ⟨geometry.threadId thread,s.instruction,0,0⟩,
          .asyncIssue ⟨⟨geometry.threadId thread,s.instruction,0⟩,.mbarrier barrier size⟩⟩] ++ effects ++
        [⟨.asynchronous (geometry.threadId thread) s.instruction 0 (2*(size/16)),
          .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx size) none⟩⟩] ∧ next.query = query := by
  classical
  have hr : (spec.route == .ctaToGlobal) = false := by
    cases hb : (spec.route == .ctaToGlobal) with
    | false => rfl
    | true => exact False.elim (hroute (beq_iff_eq.mp hb))
  unfold evalBulkCopy at h
  simp only [hr] at h
  repeat' first
    | contradiction
    | simp only [except_error_bind,except_throw] at h
    | obtain ⟨value,hvalue,h⟩ := except_bind_success _ _ _ h
    | split at h
  all_goals
    have hcompletion := hvalue
    all_goals
      simp only [pure,Except.pure,Except.ok.injEq] at hcompletion
      cases hcompletion
      cases h
      refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
      rotate_left 6
      · assumption
      · assumption
      · rfl
      · rfl


end PTX.Model.MachineState
