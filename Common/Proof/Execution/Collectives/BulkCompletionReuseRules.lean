import Common.PTX.MemoryModel.Relations.WgmmaOrdering
namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}
set_option maxHeartbeats 4000000

/-- Existing async-to-generic publication is retained exactly. The new
same-CTA async branch cannot manufacture a different proxy for this event. -/
theorem bulk_completion_generic_iff (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (base : Rel Nat) (b : PhysicalByte)
    (effect destination : Nat) (generic : g.memoryProxy destination .generic) :
    g.bulkCompletionCause matching base b effect destination ↔
      ∃ waitId ax ay,g.bulkAcquiringCompletion matching effect waitId ∧
        g.accessesAddress effect ax b ∧ g.accessesAddress destination ay b ∧
        g.memoryProxy effect .async ∧ g.genericProxyLeg base waitId destination ax ay := by
  constructor
  · rintro ⟨waitId,ax,ay,acquired,hx,hy,asyncSource,proxy,leg⟩
    exact ⟨waitId,ax,ay,acquired,hx,hy,asyncSource,leg⟩
  · rintro ⟨waitId,ax,ay,acquired,hx,hy,asyncSource,leg⟩
    exact ⟨waitId,ax,ay,acquired,hx,hy,asyncSource,Or.inl generic,leg⟩

/-- A completed bulk write precedes a later ordinary-copy async data effect
in the same CTA and at the same virtual byte. Completion remains outside BC:
only the real wait -> next issue -> next data suffix uses the transitive
base. WGMMA issue-to-input shortcuts are not used or introduced here. -/
theorem bulk_buffer_reuse_after_acquire (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (effect waitId nextIssue nextEffect : Nat)
    (address : ByteAddress)
    (acquired : g.bulkAcquiringCompletion matching effect waitId)
    (source : g.accessesAddress effect address byte)
    (destination : g.accessesAddress nextEffect address byte)
    (sourceProxy : g.memoryProxy effect .async)
    (destinationProxy : g.memoryProxy nextEffect .async)
    (sameCTA : g.sameCTA effect nextEffect)
    (before : g.po waitId nextIssue)
    (nextData : g.asyncIssueOrder nextIssue nextEffect) :
    g.wgmmaAwareCause barriers matching byte effect nextEffect := by
  apply g.copy_aware_cause_subset_wgmma_cause barriers matching byte
  apply g.bulk_publication_into_copy_aware_cause barriers matching byte effect nextEffect
  refine ⟨waitId,address,address,acquired,source,destination,sourceProxy,
    Or.inr ⟨destinationProxy,sameCTA⟩,Or.inl ⟨rfl,?_⟩⟩
  exact Rel.tc_trans (g.po_into_copy_aware_base barriers matching before)
    (Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl nextData))))))

#print axioms bulk_completion_generic_iff
#print axioms bulk_buffer_reuse_after_acquire
end PTX.Model.ExecutionGraph
