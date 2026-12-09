import Common.PTX.MemoryModel.Relations.WgmmaOrdering
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}
/-- An already-derived base path preserves same-CTA async visibility at
the same byte address. It creates no extra issue or completion edge. -/
theorem same_cta_async_base_into_cause
    (g : ExecutionGraph Byte) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (first last : Nat) (address : ByteAddress)
    (firstAccess : g.accessesAddress first address byte) (lastAccess : g.accessesAddress last address byte)
    (firstProxy : g.memoryProxy first .async) (lastProxy : g.memoryProxy last .async)
    (sameCTA : g.sameCTA first last)
    (before : g.wgmmaAwareBaseCausality barriers matching first last) :
    g.wgmmaAwareCause barriers matching byte first last := by
  exact Or.inl (Or.inl (Or.inl (Or.inl
    ⟨address,address,.async,.async,firstAccess,lastAccess,firstProxy,lastProxy,
      Or.inr (Or.inl ⟨rfl,rfl,sameCTA,before⟩)⟩)))
#print axioms same_cta_async_base_into_cause
end PTX.Model.ExecutionGraph
