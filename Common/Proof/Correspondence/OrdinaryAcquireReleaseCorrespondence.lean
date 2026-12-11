import Common.Proof.Correspondence.OrdinaryAcquireReleaseSpecification

namespace PTX.Model.OrdinaryAcquireReleaseSpecification
variable {Byte : Type}

theorem memory_view (g : ExecutionGraph Byte) (id : Nat) (memory : MemoryOperation Byte) :
    g.memory? id = some memory ↔
      ∃ event, g.event? id = some event ∧ event.memory? = some memory := by
  cases found : g.event? id with
  | none => simp [ExecutionGraph.memory?, found]
  | some event => simp [ExecutionGraph.memory?, found]

private theorem memory_kind (event : Event Byte) (memory : MemoryOperation Byte) :
    event.memory? = some memory ↔ event.kind = .memory memory := by
  cases event with
  | mk origin kind => cases kind <;> simp [Event.memory?]

private theorem memory_release (event : Event Byte) (memory : MemoryOperation Byte)
    (found : event.memory? = some memory) :
    event.hasRelease = true ↔
      memory.attributes.semantics = .release ∨ memory.attributes.semantics = .acqRel := by
  have kind := (memory_kind event memory).mp found
  cases sem : memory.attributes.semantics <;> simp [Event.hasRelease, kind, sem]

private theorem memory_acquire (event : Event Byte) (memory : MemoryOperation Byte)
    (found : event.memory? = some memory) :
    event.hasAcquire = true ↔ memory.kind ≠ .reduction ∧
      (memory.attributes.semantics = .acquire ∨ memory.attributes.semantics = .acqRel) := by
  have kind := (memory_kind event memory).mp found
  cases operation : memory.kind <;> cases sem : memory.attributes.semantics <;>
    simp [Event.hasAcquire, kind, operation, sem]

theorem strong_write_iff (g : ExecutionGraph Byte) (id : Nat) :
    g.strongWrite id ↔ StrongWrite g id := by
  constructor
  · rintro ⟨event, actual, memory, access, scope, selected, writing, scopeFound⟩
    exact ⟨memory, access, scope, (memory_view g id memory).mpr ⟨event, actual, selected⟩, writing, scopeFound⟩
  · rintro ⟨memory, access, scope, selected, writing, scopeFound⟩
    obtain ⟨event, actual, selected⟩ := (memory_view g id memory).mp selected
    exact ⟨event, actual, memory, access, scope, selected, writing, scopeFound⟩

theorem strong_read_iff (g : ExecutionGraph Byte) (id : Nat) :
    g.strongRead id ↔ StrongRead g id := by
  constructor
  · rintro ⟨event, actual, memory, access, scope, selected, reading, notReduction, scopeFound⟩
    exact ⟨memory, access, scope, (memory_view g id memory).mpr ⟨event, actual, selected⟩,
      reading, notReduction, scopeFound⟩
  · rintro ⟨memory, access, scope, selected, reading, notReduction, scopeFound⟩
    obtain ⟨event, actual, selected⟩ := (memory_view g id memory).mp selected
    exact ⟨event, actual, memory, access, scope, selected, reading, notReduction, scopeFound⟩

theorem release_memory_iff (g : ExecutionGraph Byte) (id : Nat) :
    ReleaseMemory g id ↔ ∃ event memory access, g.event? id = some event ∧
      event.memory? = some memory ∧ memory.write = some access ∧ event.hasRelease = true := by
  constructor
  · rintro ⟨memory, access, selected, writing, release⟩
    obtain ⟨event, actual, selected⟩ := (memory_view g id memory).mp selected
    exact ⟨event, memory, access, actual, selected, writing, (memory_release event memory selected).mpr release⟩
  · rintro ⟨event, memory, access, actual, selected, writing, release⟩
    exact ⟨memory, access, (memory_view g id memory).mpr ⟨event, actual, selected⟩,
      writing, (memory_release event memory selected).mp release⟩

theorem acquire_memory_iff (g : ExecutionGraph Byte) (id : Nat) :
    AcquireMemory g id ↔ ∃ event memory access, g.event? id = some event ∧
      event.memory? = some memory ∧ memory.read = some access ∧ event.hasAcquire = true := by
  constructor
  · rintro ⟨memory, access, selected, reading, notReduction, acquire⟩
    obtain ⟨event, actual, selected⟩ := (memory_view g id memory).mp selected
    exact ⟨event, memory, access, actual, selected, reading,
      (memory_acquire event memory selected).mpr ⟨notReduction, acquire⟩⟩
  · rintro ⟨event, memory, access, actual, selected, reading, acquire⟩
    exact ⟨memory, access, (memory_view g id memory).mpr ⟨event, actual, selected⟩,
      reading, (memory_acquire event memory selected).mp acquire⟩

theorem release_fence_iff (g : ExecutionGraph Byte) (id : Nat) :
    ReleaseFence g id ↔ ∃ event, g.event? id = some event ∧ event.releaseFence := by
  constructor
  · rintro ⟨event, scope, actual, release | acqRel | sc⟩
    · exact ⟨event, actual, .release, scope, release, rfl⟩
    · exact ⟨event, actual, .acqRel, scope, acqRel, rfl⟩
    · exact ⟨event, actual, .sc, scope, sc, rfl⟩
  · rintro ⟨event, actual, sem, scope, kind, release⟩
    refine ⟨event, scope, actual, ?_⟩
    cases sem <;> simp_all [FenceSemantics.hasRelease]

theorem acquire_fence_iff (g : ExecutionGraph Byte) (id : Nat) :
    AcquireFence g id ↔ ∃ event, g.event? id = some event ∧ event.acquireFence := by
  constructor
  · rintro ⟨event, scope, actual, acquire | acqRel | sc⟩
    · exact ⟨event, actual, .acquire, scope, acquire, rfl⟩
    · exact ⟨event, actual, .acqRel, scope, acqRel, rfl⟩
    · exact ⟨event, actual, .sc, scope, sc, rfl⟩
  · rintro ⟨event, actual, sem, scope, kind, acquire⟩
    refine ⟨event, scope, actual, ?_⟩
    cases sem <;> simp_all [FenceSemantics.hasAcquire]

/-- Under real program order, scope comparability is already supplied by
that order. The remaining moral-strength requirements are equal proxies
and the complete selected location. RMW's other facet is recovered from
well-formedness, rather than assumed to have that location. -/
theorem strong_of_po_iff_selected_location (g : ExecutionGraph Byte)
    (wellFormed : ∀ id memory, g.memory? id = some memory → memory.wellFormed)
    (first last : Nat) (left right : MemoryOperation Byte) (a b : MemoryAccess Byte)
    (leftActual : g.memory? first = some left) (rightActual : g.memory? last = some right)
    (leftFacet : left.read = some a ∨ left.write = some a)
    (rightFacet : right.read = some b ∨ right.write = some b) (ordered : g.po first last) :
    g.strong first last ↔ left.attributes.proxy = right.attributes.proxy ∧
      a.footprint.completelyOverlap b.footprint := by
  obtain ⟨leftEvent, leftFound, leftMemory⟩ := (memory_view g first left).mp leftActual
  obtain ⟨rightEvent, rightFound, rightMemory⟩ := (memory_view g last right).mp rightActual
  have strength : g.strong first last ↔ left.morallyStrong g.po first last right := by
    constructor
    · rintro ⟨e, f, he, hf, strong⟩
      have sameLeft := Option.some.inj (he.symm.trans leftFound)
      have sameRight := Option.some.inj (hf.symm.trans rightFound)
      subst e; subst f
      simpa only [Event.morallyStrong, leftMemory, rightMemory] using strong
    · intro strong
      exact ⟨leftEvent, rightEvent, leftFound, rightFound,
        by simpa only [Event.morallyStrong, leftMemory, rightMemory] using strong⟩
  rw [strength]
  constructor
  · rintro ⟨_, proxy, locations⟩
    exact ⟨proxy, locations a b leftFacet rightFacet⟩
  · rintro ⟨proxy, same⟩
    refine ⟨Or.inl ordered, proxy, ?_⟩
    intro c d hc hd
    have ca := MemoryOperation.wellFormed_same_interval left (wellFormed first left leftActual) c a hc leftFacet
    have bd := MemoryOperation.wellFormed_same_interval right (wellFormed last right rightActual) b d rightFacet hd
    exact ⟨ca.1.trans (same.1.trans bd.1),
      ca.2.1.trans (same.2.1.trans bd.2.1), ca.2.2.trans (same.2.2.trans bd.2.2)⟩

theorem release_pattern_iff (g : ExecutionGraph Byte)
    (wellFormed : ∀ id memory, g.memory? id = some memory → memory.wellFormed) (first write : Nat) :
    g.ordinaryReleasePattern first write ↔ ReleasePattern g first write := by
  constructor
  · rintro (⟨same, strong, event, actual, release⟩ | ⟨ordered, strong, fence | memory⟩)
    · have typed := (strong_write_iff g write).mp strong
      obtain ⟨m, a, scope, selected, writing, scopeFound⟩ := typed
      obtain ⟨e, he, selected⟩ := (memory_view g write m).mp selected
      have eventSame := Option.some.inj ((same ▸ actual).symm.trans he)
      subst event
      exact Or.inl ⟨same, ⟨m, a, scope, (memory_view g write m).mpr ⟨e, he, selected⟩, writing, scopeFound⟩,
        (release_memory_iff g first).mpr ⟨e, m, a, actual, selected, writing, release⟩⟩
    · exact Or.inr ⟨ordered, (strong_write_iff g write).mp strong, Or.inl ((release_fence_iff g first).mpr fence)⟩
    · obtain ⟨related, event, left, a, actual, selected, writing, release⟩ := memory
      obtain ⟨right, b, scope, rightActual, rightWrite, _⟩ := (strong_write_iff g write).mp strong
      have leftActual := (memory_view g first left).mpr ⟨event, actual, selected⟩
      have locations := (strong_of_po_iff_selected_location g wellFormed first write left right a b
        leftActual rightActual (Or.inr writing) (Or.inr rightWrite) ordered).mp related
      exact Or.inr ⟨ordered, (strong_write_iff g write).mp strong, Or.inr
        ⟨(release_memory_iff g first).mpr ⟨event, left, a, actual, selected, writing, release⟩,
          left, right, a, b, leftActual, rightActual, writing, rightWrite, locations⟩⟩
  · rintro (⟨same, strong, release⟩ | ⟨ordered, strong, fence | ⟨release, locations⟩⟩)
    · obtain ⟨event, memory, access, actual, _, _, release⟩ := (release_memory_iff g first).mp release
      exact Or.inl ⟨same, (strong_write_iff g write).mpr strong, event, actual, release⟩
    · exact Or.inr ⟨ordered, (strong_write_iff g write).mpr strong, Or.inl ((release_fence_iff g first).mp fence)⟩
    · obtain ⟨left, right, a, b, leftActual, rightActual, writing, rightWrite, locations⟩ := locations
      have related := (strong_of_po_iff_selected_location g wellFormed first write left right a b
        leftActual rightActual (Or.inr writing) (Or.inr rightWrite) ordered).mpr locations
      exact Or.inr ⟨ordered, (strong_write_iff g write).mpr strong,
        Or.inr ⟨related, (release_memory_iff g first).mp release⟩⟩

theorem acquire_pattern_iff (g : ExecutionGraph Byte)
    (wellFormed : ∀ id memory, g.memory? id = some memory → memory.wellFormed) (read last : Nat) :
    g.ordinaryAcquirePattern read last ↔ AcquirePattern g read last := by
  constructor
  · rintro (⟨same, strong, event, actual, acquire⟩ | ⟨ordered, strong, fence | memory⟩)
    · have typed := (strong_read_iff g read).mp strong
      obtain ⟨m, a, scope, selected, reading, notReduction, scopeFound⟩ := typed
      obtain ⟨e, he, selected⟩ := (memory_view g read m).mp selected
      have eventSame := Option.some.inj ((same.symm ▸ actual).symm.trans he)
      subst event
      exact Or.inl ⟨same,
        ⟨m, a, scope, (memory_view g read m).mpr ⟨e, he, selected⟩, reading, notReduction, scopeFound⟩,
        (acquire_memory_iff g last).mpr ⟨e, m, a, actual, selected, reading, acquire⟩⟩
    · exact Or.inr ⟨ordered, (strong_read_iff g read).mp strong, Or.inl ((acquire_fence_iff g last).mpr fence)⟩
    · obtain ⟨related, event, right, b, actual, selected, reading, acquire⟩ := memory
      obtain ⟨left, a, scope, leftActual, leftRead, _⟩ := (strong_read_iff g read).mp strong
      have rightActual := (memory_view g last right).mpr ⟨event, actual, selected⟩
      have locations := (strong_of_po_iff_selected_location g wellFormed read last left right a b
        leftActual rightActual (Or.inl leftRead) (Or.inl reading) ordered).mp related
      exact Or.inr ⟨ordered, (strong_read_iff g read).mp strong, Or.inr
        ⟨(acquire_memory_iff g last).mpr ⟨event, right, b, actual, selected, reading, acquire⟩,
          left, right, a, b, leftActual, rightActual, leftRead, reading, locations⟩⟩
  · rintro (⟨same, strong, acquire⟩ | ⟨ordered, strong, fence | ⟨acquire, locations⟩⟩)
    · obtain ⟨event, memory, access, actual, _, _, acquire⟩ := (acquire_memory_iff g last).mp acquire
      exact Or.inl ⟨same, (strong_read_iff g read).mpr strong, event, actual, acquire⟩
    · exact Or.inr ⟨ordered, (strong_read_iff g read).mpr strong, Or.inl ((acquire_fence_iff g last).mp fence)⟩
    · obtain ⟨left, right, a, b, leftActual, rightActual, leftRead, reading, locations⟩ := locations
      have related := (strong_of_po_iff_selected_location g wellFormed read last left right a b
        leftActual rightActual (Or.inl leftRead) (Or.inl reading) ordered).mpr locations
      exact Or.inr ⟨ordered, (strong_read_iff g read).mpr strong,
        Or.inr ⟨related, (acquire_memory_iff g last).mp acquire⟩⟩

theorem synchronizes_iff (g : ExecutionGraph Byte)
    (wellFormed : ∀ id memory, g.memory? id = some memory → memory.wellFormed) (first last : Nat) :
    g.acquireReleaseSW first last ↔ Synchronizes g first last := by
  simp only [ExecutionGraph.acquireReleaseSW, Synchronizes,
    release_pattern_iff g wellFormed, acquire_pattern_iff g wellFormed]

#print axioms strong_of_po_iff_selected_location
#print axioms release_pattern_iff
#print axioms acquire_pattern_iff
#print axioms synchronizes_iff
end PTX.Model.OrdinaryAcquireReleaseSpecification
