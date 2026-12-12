import Frontend.NativeAllocationFrameRules

namespace PTX.Model.Source
universe u

/-- Any already resolved physical byte/value remains resolved after a
compatible layout extension. The forward fact needs only this byte, not
allocation of the entire footprint or any execution/consistency premise. -/
theorem NativeMemoryExtends.physical_forward {Byte : Type u} {before after : MemoryEnvironment}
    (extension : NativeMemoryExtends before after) (access : MemoryAccess Byte)
    (byte : PhysicalByte) (value : Byte) (physical : access.atPhysical before.layout byte value) :
    access.atPhysical after.layout byte value := by
  obtain ⟨address,atAddress,mapped⟩:=physical
  exact ⟨address,atAddress,extension.layout address byte mapped⟩

#print axioms NativeMemoryExtends.physical_forward
end PTX.Model.Source
