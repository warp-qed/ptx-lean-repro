import Common.PTX.MemoryModel.Relations.WgmmaOrdering
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}
/-- Actual acquired bulk data precedes a same-CTA WGMMA read when the real
acquire is base-before that operation at the same virtual byte. -/
theorem bulk_acquired_before_wgmma_read
    (g : ExecutionGraph Byte) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (effect waitId operation read : Nat) (address : ByteAddress)
    (acquired : g.bulkAcquiringCompletion matching effect waitId)
    (readOf : g.wgmmaReadOf operation read)
    (source : g.accessesAddress effect address byte) (destination : g.accessesAddress read address byte)
    (asyncProxy : g.memoryProxy effect .async) (sameCTA : g.sameCTA effect read)
    (before : g.wgmmaAwareBaseCausality barriers matching waitId operation) :
    g.wgmmaAwareCause barriers matching byte effect read := by
  apply g.bulk_to_wgmma_into_cause barriers matching byte effect read
  exact ⟨waitId,operation,address,address,acquired,readOf,source,destination,asyncProxy,
    Or.inl ⟨sameCTA,Or.inl ⟨rfl,before⟩⟩⟩
#print axioms bulk_acquired_before_wgmma_read
end PTX.Model.ExecutionGraph
