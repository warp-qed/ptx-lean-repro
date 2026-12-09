import Common.PTX.MemoryModel.Relations.WgmmaOrdering

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

theorem wgmmaAwareProxyPreserved_iff_without_completions
    (g : ExecutionGraph Byte) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (noBarrier : ∀ id,g.mbarrier? id=none) (noWait : ∀ id,g.asyncWait? id=none)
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
    · obtain ⟨wait,_,_,_,_,hw,_⟩ := hgroup
      rw [noWait wait] at hw
      cases hw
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
    · obtain ⟨_,wait,_,_,_,_,_,hw,_⟩ := hwg
      rw [noWait wait] at hw
      cases hw
    · obtain ⟨wait,_,_,hacq,_⟩ := hdesc
      obtain ⟨_,record,_,_,_,hm,_⟩ := hacq
      rw [noBarrier wait] at hm
      cases hm
  · exact Or.inl

/-- This removes no ordering rule by fiat. Actual absent mbarrier and group
wait events make every instruction-specific completion alternative impossible;
the full computed base and all explicit/API proxy paths remain intact. -/
theorem wgmmaAwareCause_iff_without_completions
    (g : ExecutionGraph Byte) (barriers : BarrierMatching) (matching : MBarrierMatching)
    (noBarrier : ∀ id,g.mbarrier? id=none) (noWait : ∀ id,g.asyncWait? id=none)
    (byte : PhysicalByte) (x y : Nat) :
    g.wgmmaAwareCause barriers matching byte x y ↔
      g.causeForBase (g.wgmmaAwareBaseCausality barriers matching) byte x y := by
  constructor
  · rintro (hp | ⟨middle,ho,hp⟩)
    · exact Or.inl ((g.wgmmaAwareProxyPreserved_iff_without_completions
        barriers matching noBarrier noWait byte x y).mp hp)
    · exact Or.inr ⟨middle,ho,(g.wgmmaAwareProxyPreserved_iff_without_completions
        barriers matching noBarrier noWait byte middle y).mp hp⟩
  · rintro (hp | ⟨middle,ho,hp⟩)
    · exact Or.inl ((g.wgmmaAwareProxyPreserved_iff_without_completions
        barriers matching noBarrier noWait byte x y).mpr hp)
    · exact Or.inr ⟨middle,ho,(g.wgmmaAwareProxyPreserved_iff_without_completions
        barriers matching noBarrier noWait byte middle y).mpr hp⟩

#print axioms wgmmaAwareCause_iff_without_completions
end PTX.Model.ExecutionGraph
