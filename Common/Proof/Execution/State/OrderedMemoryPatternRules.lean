import Common.PTX.MemoryModel.Relations.Ordering

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

/-- Address aliases are part of the memory method, not just a physical
location. Within program order no extra mutual-scope condition is needed,
but the method and all read/write intervals must still agree. -/
theorem ordered_memory_strength_iff (g : ExecutionGraph Byte)
    (first last : Nat) (left right : Event Byte) (m n : MemoryOperation Byte)
    (before : g.po first last)
    (leftEvent : g.event? first = some left)
    (rightEvent : g.event? last = some right)
    (leftMemory : left.memory? = some m) (rightMemory : right.memory? = some n) :
    g.strong first last ↔
      m.attributes.proxy = n.attributes.proxy ∧
      (∀ a b, (m.read = some a ∨ m.write = some a) →
        (n.read = some b ∨ n.write = some b) →
        a.footprint.completelyOverlap b.footprint) := by
  constructor
  · rintro ⟨e,f,he,hf,strength⟩
    have sameLeft := Option.some.inj (he.symm.trans leftEvent)
    have sameRight := Option.some.inj (hf.symm.trans rightEvent)
    subst e
    subst f
    simpa [Event.morallyStrong,leftMemory,rightMemory,
      MemoryOperation.morallyStrong,before] using strength
  · intro sameMethod
    refine ⟨left,right,leftEvent,rightEvent,?_⟩
    simpa [Event.morallyStrong,leftMemory,rightMemory,
      MemoryOperation.morallyStrong,before] using sameMethod

private theorem memory_not_release_fence (event : Event Byte) (m : MemoryOperation Byte)
    (memory : event.memory? = some m) : ¬event.releaseFence := by
  rcases event with ⟨origin,kind⟩
  cases kind <;> simp_all [Event.memory?,Event.releaseFence]

private theorem memory_not_acquire_fence (event : Event Byte) (m : MemoryOperation Byte)
    (memory : event.memory? = some m) : ¬event.acquireFence := by
  rcases event with ⟨origin,kind⟩
  cases kind <;> simp_all [Event.memory?,Event.acquireFence]

/-- §8.8's release-operation followed by a strong write. The earlier
release's scope need not include any additional thread merely to form the
same-thread sequence. Inter-thread SW still checks its two anchors. -/
theorem ordinary_release_continuation_iff (g : ExecutionGraph Byte)
    (first write : Nat) (left right : Event Byte) (m n : MemoryOperation Byte)
    (access : MemoryAccess Byte)
    (before : g.po first write)
    (leftEvent : g.event? first = some left)
    (rightEvent : g.event? write = some right)
    (leftMemory : left.memory? = some m) (rightMemory : right.memory? = some n)
    (releases : left.hasRelease = true) (writes : m.write = some access)
    (strongWrite : g.strongWrite write) :
    g.ordinaryReleasePattern first write ↔
      m.attributes.proxy = n.attributes.proxy ∧
      (∀ a b, (m.read = some a ∨ m.write = some a) →
        (n.read = some b ∨ n.write = some b) →
        a.footprint.completelyOverlap b.footprint) := by
  rw [←g.ordered_memory_strength_iff first write left right m n before
    leftEvent rightEvent leftMemory rightMemory]
  constructor
  · intro pattern
    rcases pattern with ⟨same,_,_⟩ | ⟨_,_,fence | ⟨strength,_⟩⟩
    · subst write
      exact False.elim (g.po_irreflexive first before)
    · rcases fence with ⟨event,found,fence⟩
      have same := Option.some.inj (found.symm.trans leftEvent)
      subst event
      exact False.elim (memory_not_release_fence left m leftMemory fence)
    · exact strength
  · intro strength
    exact Or.inr ⟨before,strongWrite,Or.inr
      ⟨strength,left,m,access,leftEvent,leftMemory,writes,releases⟩⟩

/-- Dual §8.8 sequence. The earlier read must be an external strong READ;
in particular red's internal arithmetic read is not admitted here. -/
theorem ordinary_acquire_continuation_iff (g : ExecutionGraph Byte)
    (read last : Nat) (left right : Event Byte) (m n : MemoryOperation Byte)
    (access : MemoryAccess Byte)
    (before : g.po read last)
    (leftEvent : g.event? read = some left)
    (rightEvent : g.event? last = some right)
    (leftMemory : left.memory? = some m) (rightMemory : right.memory? = some n)
    (acquires : right.hasAcquire = true) (reads : n.read = some access)
    (strongRead : g.strongRead read) :
    g.ordinaryAcquirePattern read last ↔
      m.attributes.proxy = n.attributes.proxy ∧
      (∀ a b, (m.read = some a ∨ m.write = some a) →
        (n.read = some b ∨ n.write = some b) →
        a.footprint.completelyOverlap b.footprint) := by
  rw [←g.ordered_memory_strength_iff read last left right m n before
    leftEvent rightEvent leftMemory rightMemory]
  constructor
  · intro pattern
    rcases pattern with ⟨same,_,_⟩ | ⟨_,_,fence | ⟨strength,_⟩⟩
    · subst last
      exact False.elim (g.po_irreflexive read before)
    · rcases fence with ⟨event,found,fence⟩
      have same := Option.some.inj (found.symm.trans rightEvent)
      subst event
      exact False.elim (memory_not_acquire_fence right n rightMemory fence)
    · exact strength
  · intro strength
    exact Or.inr ⟨before,strongRead,Or.inr
      ⟨strength,right,n,access,rightEvent,rightMemory,reads,acquires⟩⟩

/-- The non-synthetic memory event selected by a strong read cannot be a
reduction, even though the internal RMW payload retains a read facet. -/
theorem reduction_not_strong_read (g : ExecutionGraph Byte)
    (id : Nat) (event : Event Byte) (operation : MemoryOperation Byte)
    (actual : g.event? id = some event)
    (memory : event.memory? = some operation)
    (reduction : operation.kind = .reduction) :
    ¬g.strongRead id := by
  rintro ⟨other,found,m,access,scope,selected,_,notReduction,_⟩
  have sameEvent := Option.some.inj (found.symm.trans actual)
  subst other
  have sameOperation := Option.some.inj (selected.symm.trans memory)
  subst m
  exact notReduction reduction

/-- No ordinary acquire pattern can begin at a reduction's internal read. -/
theorem reduction_not_ordinary_acquire (g : ExecutionGraph Byte)
    (id last : Nat) (event : Event Byte) (operation : MemoryOperation Byte)
    (actual : g.event? id = some event)
    (memory : event.memory? = some operation)
    (reduction : operation.kind = .reduction) :
    ¬g.ordinaryAcquirePattern id last := by
  intro pattern
  have impossible := g.reduction_not_strong_read id event operation actual memory reduction
  rcases pattern with ⟨_,strong,_⟩ | ⟨_,strong,_⟩
  · exact impossible strong
  · exact impossible strong

#print axioms ordered_memory_strength_iff
#print axioms ordinary_release_continuation_iff
#print axioms ordinary_acquire_continuation_iff
#print axioms reduction_not_strong_read
#print axioms reduction_not_ordinary_acquire
end ExecutionGraph
end PTX.Model
