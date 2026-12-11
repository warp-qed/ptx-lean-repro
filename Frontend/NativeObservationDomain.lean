import Frontend.NativeAllocationRules
import Common.Proof.Correspondence.ObserverDomainConstruction
namespace PTX.Model.Source

/-- Enumerate actual finite table bytes; the filter keeps global state-space
views, including views on any represented device and all physical aliases. -/
noncomputable def nativeGlobalObservationCandidates (regions : List NativeAllocation) :
    List GlobalObservationSite := by
  classical
  exact (regions.flatMap fun region => (List.range region.size).map fun index =>
    (⟨⟨region.space,BitVec.ofNat 64 (region.base.toNat+index)⟩,
      ⟨region.allocation,region.allocationOffset+index⟩⟩ : GlobalObservationSite)).filter
    (fun site => decide (∃ device,site.address.space=.global device))

private theorem candidate_source (regions : List NativeAllocation) (site : GlobalObservationSite)
    (member : site∈nativeGlobalObservationCandidates regions) :
    (∃ device,site.address.space=.global device) ∧
    ∃ region∈regions,∃ index<region.size,
      site=⟨⟨region.space,BitVec.ofNat 64 (region.base.toNat+index)⟩,
        ⟨region.allocation,region.allocationOffset+index⟩⟩ := by
  classical
  have selected := List.mem_filter.mp member
  refine ⟨of_decide_eq_true selected.2,?_⟩
  obtain ⟨region,known,within⟩ := List.mem_flatMap.mp selected.1
  obtain ⟨index,range,same⟩ := List.mem_map.mp within
  exact ⟨region,known,index,List.mem_range.mp range,same.symm⟩

private theorem region_site_resolved (regions : List NativeAllocation)
    (valid : nativeAllocationsValid regions) (region : NativeAllocation) (member : region∈regions)
    (index : Nat) (within : index<region.size) :
    nativeAllocationLayout regions ⟨region.space,BitVec.ofNat 64 (region.base.toNat+index)⟩ =
      some ⟨region.allocation,region.allocationOffset+index⟩ := by
  have bound := valid.1 region member
  have byteNat : (BitVec.ofNat 64 (region.base.toNat+index)).toNat=region.base.toNat+index :=
    Nat.mod_eq_of_lt (by change region.base.toNat+region.size≤2^64 at bound;omega)
  apply (nativeAllocationLayout_resolves_iff regions _ _ valid).mpr
  refine ⟨region,member,?_,?_⟩
  · change region.space=region.space ∧
      region.base.toNat≤(BitVec.ofNat 64 (region.base.toNat+index)).toNat ∧
      (BitVec.ofNat 64 (region.base.toNat+index)).toNat<region.base.toNat+region.size
    rw [byteNat]
    exact ⟨rfl,by omega,by omega⟩
  · simp only [NativeAllocation.physicalAt,byteNat,Nat.add_sub_cancel_left]

/-- A real checked finite native table always supplies a finite complete
Observer domain. This does not assume an output, Oracle or race freedom. -/
noncomputable def nativeGlobalObservationDomain (regions : List NativeAllocation)
    (valid : nativeAllocationsValid regions) : GlobalObservationDomain (nativeAllocationLayout regions) :=
  GlobalObservationDomain.ofCandidates _ (nativeGlobalObservationCandidates regions)
    (fun site member => (candidate_source regions site member).1)
    (by
      intro site member
      obtain ⟨_,region,known,index,within,rfl⟩ := candidate_source regions site member
      exact region_site_resolved regions valid region known index within)
    (by
      intro device offset physical mapped
      obtain ⟨region,known,contains,same⟩ :=
        (nativeAllocationLayout_resolves_iff regions _ _ valid).mp mapped
      change MemorySpace.global device=region.space ∧ region.base.toNat≤offset.toNat ∧
        offset.toNat<region.base.toNat+region.size at contains
      let index := offset.toNat-region.base.toNat
      have within : index<region.size := by dsimp [index];have := contains.2;omega
      let site : GlobalObservationSite :=
        ⟨⟨region.space,BitVec.ofNat 64 (region.base.toNat+index)⟩,
          ⟨region.allocation,region.allocationOffset+index⟩⟩
      have member : site∈nativeGlobalObservationCandidates regions := by
        classical
        apply List.mem_filter.mpr
        refine ⟨List.mem_flatMap.mpr ⟨region,known,List.mem_map.mpr
          ⟨index,List.mem_range.mpr within,rfl⟩⟩,?_⟩
        exact decide_eq_true ⟨device,contains.1.symm⟩
      refine List.mem_map.mpr ⟨site,member,?_⟩
      change (⟨region.allocation,region.allocationOffset+index⟩ : PhysicalByte)=physical
      exact same)

noncomputable def checkedNativeGlobalObservationDomain (addressing : AddressModel)
    (parameters : EntryParameterImage) (regions : List NativeAllocation) (memory : MemoryEnvironment)
    (checked : checkedNativeAllocationMemory addressing parameters regions=.ok memory) :
    GlobalObservationDomain memory.layout := by
  obtain ⟨_,valid,_,layout,_⟩ := checkedNativeAllocationMemory_sound addressing parameters regions memory checked
  rw [layout]
  exact nativeGlobalObservationDomain regions valid

#print axioms nativeGlobalObservationDomain
#print axioms checkedNativeGlobalObservationDomain
end PTX.Model.Source
