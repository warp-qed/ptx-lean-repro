import Frontend.NativeAllocationRules

namespace PTX.Model.Source

/-- A larger partial layout keeps every previously allocated byte. Address
interpretation and immutable entry parameters stay exact. This is a derived
frontend relation, not an extra Kernel Pre or consistency constraint. -/
structure NativeMemoryExtends (before after : MemoryEnvironment) : Prop where
  addressing : after.addressing = before.addressing
  parameters : after.entryParameters = before.entryParameters
  layout : ∀ address physical, before.layout address = some physical →
    after.layout address = some physical

theorem NativeAllocation.compatible_symm (left right : NativeAllocation)
    (compatible : left.compatible right) : right.compatible left := by
  rcases compatible with absent | ⟨allocation, shift⟩
  · left
    rintro ⟨space, rightPositive, leftPositive, first, last⟩
    exact absent ⟨space.symm, leftPositive, rightPositive, last, first⟩
  · exact Or.inr ⟨allocation.symm, shift.symm⟩

/-- Appending views does not silently skip their validation. Compatible
aliases are allowed; disjointness is sufficient but not required. -/
theorem nativeAllocationsValid_append (before extra : List NativeAllocation)
    (validBefore : nativeAllocationsValid before) (validExtra : nativeAllocationsValid extra)
    (cross : ∀ left ∈ before, ∀ right ∈ extra, left.compatible right) :
    nativeAllocationsValid (before ++ extra) := by
  constructor
  · intro region member
    rcases List.mem_append.mp member with old | new
    · exact validBefore.1 region old
    · exact validExtra.1 region new
  · intro left leftMember right rightMember
    rcases List.mem_append.mp leftMember with oldLeft | newLeft <;>
      rcases List.mem_append.mp rightMember with oldRight | newRight
    · exact validBefore.2 left oldLeft right oldRight
    · exact cross left oldLeft right newRight
    · exact NativeAllocation.compatible_symm right left (cross right oldRight left newLeft)
    · exact validExtra.2 left newLeft right newRight

/-- Existing successful lookups are preserved by ANY valid table containing
all original views, independent of table order. Conflicting aliases cannot
be hidden by prefix priority because the entire larger table is valid. -/
theorem nativeAllocationLayout_extension (before after : List NativeAllocation)
    (validBefore : nativeAllocationsValid before) (validAfter : nativeAllocationsValid after)
    (included : ∀ region ∈ before, region ∈ after)
    (address : ByteAddress) (physical : PhysicalByte)
    (mapped : nativeAllocationLayout before address = some physical) :
    nativeAllocationLayout after address = some physical := by
  obtain ⟨region, member, contains, value⟩ :=
    (nativeAllocationLayout_resolves_iff before address physical validBefore).mp mapped
  exact (nativeAllocationLayout_resolves_iff after address physical validAfter).mpr
    ⟨region, included region member, contains, value⟩

/-- Both successful real constructors supply validity and exact layout.
No caller asserts a hoped-for layout equality for unrelated addresses. -/
theorem checkedNativeAllocationMemory_extension
    (addressing : AddressModel) (parameters : EntryParameterImage)
    (before after : List NativeAllocation) (oldMemory newMemory : MemoryEnvironment)
    (oldChecked : checkedNativeAllocationMemory addressing parameters before = .ok oldMemory)
    (newChecked : checkedNativeAllocationMemory addressing parameters after = .ok newMemory)
    (included : ∀ region ∈ before, region ∈ after) :
    NativeMemoryExtends oldMemory newMemory := by
  obtain ⟨oldFits, oldValid, oldAddressing, oldLayout, oldParameters⟩ :=
    checkedNativeAllocationMemory_sound addressing parameters before oldMemory oldChecked
  obtain ⟨newFits, newValid, newAddressing, newLayout, newParameters⟩ :=
    checkedNativeAllocationMemory_sound addressing parameters after newMemory newChecked
  refine ⟨newAddressing.trans oldAddressing.symm, newParameters.trans oldParameters.symm, ?_⟩
  intro address physical mapped
  rw [oldLayout] at mapped
  rw [newLayout]
  exact nativeAllocationLayout_extension before after oldValid newValid included address physical mapped

/-- A checked original environment and valid compatible extras construct an
actual checked larger environment, retaining all original width checks. -/
theorem checkedNativeAllocationMemory_append
    (addressing : AddressModel) (parameters : EntryParameterImage)
    (before extra : List NativeAllocation) (oldMemory : MemoryEnvironment)
    (oldChecked : checkedNativeAllocationMemory addressing parameters before = .ok oldMemory)
    (extraValid : nativeAllocationsValid extra)
    (extraFits : ∀ region ∈ extra, region.fitsWidths addressing.widths)
    (cross : ∀ left ∈ before, ∀ right ∈ extra, left.compatible right) :
    ∃ newMemory, checkedNativeAllocationMemory addressing parameters (before ++ extra) = .ok newMemory ∧
      NativeMemoryExtends oldMemory newMemory := by
  obtain ⟨oldFits, oldValid, _⟩ :=
    checkedNativeAllocationMemory_sound addressing parameters before oldMemory oldChecked
  have valid := nativeAllocationsValid_append before extra oldValid extraValid cross
  have fits : ∀ region ∈ before ++ extra, region.fitsWidths addressing.widths := by
    intro region member
    rcases List.mem_append.mp member with old | new
    · exact oldFits region old
    · exact extraFits region new
  have checked := checkedNativeAllocationMemory_of_layout addressing parameters (before ++ extra)
    (nativeAllocationLayout (before ++ extra)) fits (by
      simp only [checkedNativeAllocationLayout, ite_eq_left valid])
  exact ⟨_, checked, checkedNativeAllocationMemory_extension addressing parameters before (before ++ extra)
    oldMemory _ oldChecked checked (fun region member => List.mem_append_left extra member)⟩

#print axioms NativeAllocation.compatible_symm
#print axioms nativeAllocationsValid_append
#print axioms nativeAllocationLayout_extension
#print axioms checkedNativeAllocationMemory_extension
#print axioms checkedNativeAllocationMemory_append
end PTX.Model.Source
