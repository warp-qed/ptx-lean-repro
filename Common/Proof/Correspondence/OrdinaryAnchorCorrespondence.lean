import Common.Proof.Correspondence.OrdinaryAnchorSpecification

namespace PTX.Model.OrdinaryAnchorSpecification
universe u
variable {Byte : Type u}

theorem scope_iff (event : Event Byte) (ordinary : Anchor event) (scope : Scope) :
    event.scope? = some scope ↔ StrongScope event scope := by
  rcases ordinary with ⟨memory, kind⟩ | ⟨semantics, declared, kind⟩
  · simp only [Event.scope?, StrongScope, kind,
      effective_scope_iff_isa_strong_memory_scope]
  · simp only [Event.scope?, StrongScope, kind, Option.some.injEq]

theorem proxy_eq (event : Event Byte) : event.proxy = ProxyTag event := by
  cases event.kind <;> rfl

/-- Ownership is an original candidate field: use its actual issuer rather
than silently equating an arbitrary MemoryOperation with its enclosing event. -/
theorem event_moral_strength_iff (left right : Event Byte)
    (leftAnchor : Anchor left) (rightAnchor : Anchor right)
    (leftOwner : left.ownershipOK) (rightOwner : right.ownershipOK)
    (po : Rel Nat) (first last : Nat) :
    left.morallyStrong po first last right ↔ MoralStrength po first last left right := by
  rcases leftAnchor with ⟨memory, leftKind⟩ | ⟨semantics, scope, leftKind⟩ <;>
    rcases rightAnchor with ⟨other, rightKind⟩ | ⟨otherSemantics, otherScope, rightKind⟩
  · have owner := leftOwner memory (by simp only [Event.memory?, leftKind])
    have otherOwner := rightOwner other (by simp only [Event.memory?, rightKind])
    simp only [Event.morallyStrong, Event.memory?, leftKind, rightKind,
      MemoryOperation.morallyStrong, MoralStrength, StrongScope, ProxyTag,
      CompleteMemoryOverlap, effective_scope_iff_isa_strong_memory_scope,
      scope_includes_participant_iff_isa, owner, otherOwner]
  · simp only [Event.morallyStrong, Event.memory?, leftKind, rightKind,
      Event.scope?, Event.proxy, MoralStrength, StrongScope, ProxyTag,
      CompleteMemoryOverlap, effective_scope_iff_isa_strong_memory_scope,
      scope_includes_participant_iff_isa, Option.some.injEq, and_true]
  · simp only [Event.morallyStrong, Event.memory?, leftKind, rightKind,
      Event.scope?, Event.proxy, MoralStrength, StrongScope, ProxyTag,
      CompleteMemoryOverlap, effective_scope_iff_isa_strong_memory_scope,
      scope_includes_participant_iff_isa, Option.some.injEq, and_true]
  · simp only [Event.morallyStrong, Event.memory?, leftKind, rightKind,
      Event.scope?, Event.proxy, MoralStrength, StrongScope, ProxyTag,
      CompleteMemoryOverlap, scope_includes_participant_iff_isa,
      Option.some.injEq, and_true]

/-- Both directions use the same actual event identities, po and ownership.
This does not assert an ISA correspondence for nonordinary control anchors. -/
theorem strong_iff (graph : ExecutionGraph Byte) (ownership : graph.eventOwnership)
    (first last : Nat)
    (leftAnchor : ∀ event, graph.event? first = some event → Anchor event)
    (rightAnchor : ∀ event, graph.event? last = some event → Anchor event) :
    graph.strong first last ↔ Strong graph first last := by
  constructor
  · rintro ⟨left, right, leftFound, rightFound, strength⟩
    exact ⟨left, right, leftFound, rightFound,
      leftAnchor left leftFound, rightAnchor right rightFound,
      (event_moral_strength_iff left right (leftAnchor left leftFound)
        (rightAnchor right rightFound) (ownership first left leftFound)
        (ownership last right rightFound) graph.po first last).mp strength⟩
  · rintro ⟨left, right, leftFound, rightFound, leftOrdinary, rightOrdinary, strength⟩
    exact ⟨left, right, leftFound, rightFound,
      (event_moral_strength_iff left right leftOrdinary rightOrdinary
        (ownership first left leftFound) (ownership last right rightFound)
        graph.po first last).mpr strength⟩

#print axioms scope_iff
#print axioms event_moral_strength_iff
#print axioms strong_iff
end PTX.Model.OrdinaryAnchorSpecification
