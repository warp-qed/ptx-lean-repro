import Frontend.NativeAllocationFrameRules

namespace PTX.Model.Source
universe u

/-- Any already allocated footprint keeps its complete physical byte/value
relation under a checked compatible extension. No constructor-specific raw
pointer or payload shape is required. Allocation must be proved by the
actual source execution; adding a view alone does not justify the converse. -/
theorem NativeMemoryExtends.allocated_access_physical_iff {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) {Byte : Type u} (access : MemoryAccess Byte)
    (allocated : access.footprint.allocated before.layout) (physical : PhysicalByte) (value : Byte) :
    access.atPhysical before.layout physical value ↔ access.atPhysical after.layout physical value := by
  constructor
  · rintro ⟨address,payload,mapped⟩
    exact ⟨address,payload,extension.layout _ _ mapped⟩
  · rintro ⟨address,payload,mapped⟩
    have inside : access.footprint.contains address:=by
      by_contra outside
      simp only [MemoryAccess.atAddress,outside,reduceDIte] at payload
      cases payload
    obtain ⟨original,oldMapped⟩:=allocated address inside
    have same : original=physical:=Option.some.inj ((extension.layout _ _ oldMapped).symm.trans mapped)
    exact ⟨address,payload,by simpa only [same] using oldMapped⟩

#print axioms NativeMemoryExtends.allocated_access_physical_iff
end PTX.Model.Source
