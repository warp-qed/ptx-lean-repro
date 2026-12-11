import Frontend.NativeAllocations

namespace PTX.Model.Source
set_option autoImplicit false

theorem NativeAllocation.overlap_of_contains (left right : NativeAllocation)
    (address : ByteAddress) (hl : left.contains address) (hr : right.contains address) :
    left.overlaps right := by
  refine ⟨hl.1.symm.trans hr.1, ?_, ?_, ?_, ?_⟩
  all_goals
    have lo := hl.2
    have ro := hr.2
    omega

/-- Compatible aliases agree byte-for-byte, including suballocation offsets. -/
theorem NativeAllocation.physicalAt_eq (left right : NativeAllocation)
    (address : ByteAddress) (compatible : left.compatible right)
    (hl : left.contains address) (hr : right.contains address) :
    left.physicalAt address = right.physicalAt address := by
  rcases compatible with disjoint | ⟨sameAllocation, sameShift⟩
  · exact False.elim (disjoint (left.overlap_of_contains right address hl hr))
  · simp only [physicalAt, PhysicalByte.mk.injEq]
    refine ⟨sameAllocation, ?_⟩
    have leftBound := hl.2.1
    have rightBound := hr.2.1
    omega

theorem nativeAllocationsValid_tail (region : NativeAllocation) (regions : List NativeAllocation)
    (valid : nativeAllocationsValid (region :: regions)) : nativeAllocationsValid regions := by
  constructor
  · intro item member
    exact valid.1 item (List.mem_cons_of_mem region member)
  · intro left leftMember right rightMember
    exact valid.2 left (List.mem_cons_of_mem region leftMember)
      right (List.mem_cons_of_mem region rightMember)

/-- Every checked view participates in the layout; lookup order cannot hide
an inconsistent overlap because compatibility was checked before lookup. -/
theorem nativeAllocationLayout_resolves_iff (regions : List NativeAllocation)
    (address : ByteAddress) (physical : PhysicalByte) :
    nativeAllocationsValid regions →
      (nativeAllocationLayout regions address = some physical ↔
        ∃ region ∈ regions, region.contains address ∧ region.physicalAt address = physical) := by
  induction regions with
  | nil => simp [nativeAllocationLayout]
  | cons head rest ih =>
      intro valid
      by_cases hit : head.contains address
      · rw [nativeAllocationLayout, if_pos hit, Option.some.injEq]
        constructor
        · intro same
          exact ⟨head, List.mem_cons_self, hit, same⟩
        · rintro ⟨region, member, contained, same⟩
          exact (head.physicalAt_eq region address
            (valid.2 head List.mem_cons_self region member) hit contained).trans same
      · rw [nativeAllocationLayout, if_neg hit, ih (nativeAllocationsValid_tail head rest valid)]
        constructor
        · rintro ⟨region, member, contained, same⟩
          exact ⟨region, List.mem_cons_of_mem head member, contained, same⟩
        · rintro ⟨region, member, contained, same⟩
          rcases List.mem_cons.mp member with equal | member
          · subst region
            exact False.elim (hit contained)
          · exact ⟨region, member, contained, same⟩

/-- A successful table check carries both actual range validity and the full
layout correspondence. These obligations are not added to a Kernel Pre. -/
theorem checkedNativeAllocationLayout_sound (regions : List NativeAllocation) (layout : Layout)
    (success : checkedNativeAllocationLayout regions = .ok layout) :
    nativeAllocationsValid regions ∧ layout = nativeAllocationLayout regions := by
  unfold checkedNativeAllocationLayout at success
  split at success
  · exact ⟨by assumption, (Except.ok.inj success).symm⟩
  · cases success

theorem checkedNativeAllocationMemory_of_layout (addressing : AddressModel)
    (parameters : EntryParameterImage) (regions : List NativeAllocation) (layout : Layout)
    (fits : ∀ region ∈ regions, region.fitsWidths addressing.widths)
    (success : checkedNativeAllocationLayout regions = .ok layout) :
    checkedNativeAllocationMemory addressing parameters regions = .ok ⟨addressing, layout, parameters⟩ := by
  simp only [checkedNativeAllocationMemory, ite_eq_left fits, success,
    bind, Except.bind, pure, Except.pure]

theorem checkedNativeAllocationMemory_sound (addressing : AddressModel)
    (parameters : EntryParameterImage) (regions : List NativeAllocation) (memory : MemoryEnvironment)
    (success : checkedNativeAllocationMemory addressing parameters regions = .ok memory) :
    (∀ region ∈ regions, region.fitsWidths addressing.widths) ∧
      nativeAllocationsValid regions ∧ memory.addressing = addressing ∧
      memory.layout = nativeAllocationLayout regions ∧ memory.entryParameters = parameters := by
  unfold checkedNativeAllocationMemory at success
  split at success
  · cases checked : checkedNativeAllocationLayout regions with
    | error error => simp [checked, bind, Except.bind] at success
    | ok layout =>
        have valid := checkedNativeAllocationLayout_sound regions layout checked
        have same : memory = ⟨addressing, layout, parameters⟩ := by
          simpa [checked, bind, Except.bind, pure, Except.pure] using success.symm
        subst memory
        exact ⟨by assumption, valid.1, rfl, valid.2, rfl⟩
  · simp [bind, Except.bind] at success

#print axioms NativeAllocation.overlap_of_contains
#print axioms NativeAllocation.physicalAt_eq
#print axioms nativeAllocationsValid_tail
#print axioms nativeAllocationLayout_resolves_iff
#print axioms checkedNativeAllocationLayout_sound
#print axioms checkedNativeAllocationMemory_of_layout
#print axioms checkedNativeAllocationMemory_sound
end PTX.Model.Source
