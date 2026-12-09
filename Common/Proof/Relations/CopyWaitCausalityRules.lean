import Common.PTX.MemoryModel.Relations.WgmmaOrdering

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

theorem wgmmaAwareProxyPreserved_iff_copy_waits_only
    (g : ExecutionGraph Byte) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (noBarrier : ∀ id,g.mbarrier? id=none) (onlyCopyWait : ∀ id point wait,g.asyncWait? id=some (point,wait) → wait.family=.copy)
    (byte : PhysicalByte) (x y : Nat) :
    g.wgmmaAwareProxyPreserved barriers matching byte x y ↔
      g.proxyPreservedBaseFor (g.wgmmaAwareBaseCausality barriers matching) byte x y := by
  constructor
  · intro h
    rcases h with hbase | hbulk | hgroup | hcopy | hbulkWg | hcopyWg | hwg | hdesc
    · exact hbase
    · obtain ⟨wait,_,_,hacq,_⟩ := hbulk
      obtain ⟨_,record,_,_,_,_,hm,_⟩ := hacq
      rw [noBarrier wait] at hm
      cases hm
    · obtain ⟨waitId,point,wait,_,_,hw,hfamily,_⟩ := hgroup
      have hc := onlyCopyWait waitId point wait hw
      rw [hc] at hfamily
      cases hfamily
    · obtain ⟨wait,_,_,hacq,_⟩ := hcopy
      obtain ⟨_,_,_,record,_,_,_,_,hm,_⟩ := hacq
      rw [noBarrier wait] at hm
      cases hm
    · obtain ⟨wait,_,_,_,hacq,_⟩ := hbulkWg
      obtain ⟨_,record,_,_,_,_,hm,_⟩ := hacq
      rw [noBarrier wait] at hm
      cases hm
    · obtain ⟨wait,_,_,_,_,hacq,_⟩ := hcopyWg
      obtain ⟨_,_,_,record,_,_,_,_,hm,_⟩ := hacq
      rw [noBarrier wait] at hm
      cases hm
    · obtain ⟨_,waitId,point,wait,_,_,_,hw,hfamily,_⟩ := hwg
      have hc := onlyCopyWait waitId point wait hw
      rw [hc] at hfamily
      cases hfamily
    · obtain ⟨wait,_,_,hacq,_⟩ := hdesc
      obtain ⟨_,record,_,_,_,hm,_⟩ := hacq
      rw [noBarrier wait] at hm
      cases hm
  · exact Or.inl

/-- Actual ordinary-copy waits remain in the computed base, including their
required-group completion edges. Only impossible mbarrier/bulk/WGMMA
publication alternatives are eliminated from actual getter/family facts. -/
theorem wgmmaAwareCause_iff_copy_waits_only
    (g : ExecutionGraph Byte) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (noBarrier : ∀ id,g.mbarrier? id=none) (onlyCopyWait : ∀ id point wait,g.asyncWait? id=some (point,wait) → wait.family=.copy)
    (byte : PhysicalByte) (x y : Nat) :
    g.wgmmaAwareCause barriers matching byte x y ↔
      g.causeForBase (g.wgmmaAwareBaseCausality barriers matching) byte x y := by
  constructor
  · rintro (hp | ⟨middle,ho,hp⟩)
    · exact Or.inl ((g.wgmmaAwareProxyPreserved_iff_copy_waits_only
        barriers matching noBarrier onlyCopyWait byte x y).mp hp)
    · exact Or.inr ⟨middle,ho,(g.wgmmaAwareProxyPreserved_iff_copy_waits_only
        barriers matching noBarrier onlyCopyWait byte middle y).mp hp⟩
  · rintro (hp | ⟨middle,ho,hp⟩)
    · exact Or.inl ((g.wgmmaAwareProxyPreserved_iff_copy_waits_only
        barriers matching noBarrier onlyCopyWait byte x y).mpr hp)
    · exact Or.inr ⟨middle,ho,(g.wgmmaAwareProxyPreserved_iff_copy_waits_only
        barriers matching noBarrier onlyCopyWait byte middle y).mpr hp⟩

#print axioms wgmmaAwareCause_iff_copy_waits_only
end PTX.Model.ExecutionGraph
