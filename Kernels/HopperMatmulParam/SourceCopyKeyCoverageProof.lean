import Kernels.HopperMatmulParam.SourceCopyIssueUniqueProof
import Common.Proof.Execution.Collectives.BulkIssueMembershipRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Each in-range tile and A/B role has a real source tag in this execution.
This is coverage of an already-complete source trace, not non-vacuity. -/
theorem source_copy_site_for_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (inventory : SourceCopyInventory p profile initial e w)
    (tile : Nat) (bound : tile < p.slices.toNat) (role : Fin 2) :
    ∃ site,site∈generationCopySiteLog p (coord p 0) p.slices inventory.log ∧
      site.1=tile ∧ site.2.1=role := by
  have keys:=generation_copy_site_keys p (coord p 0) p.slices inventory.log inventory.trace
    pre.atLeastTwoSlices (pre_slice_bound p initial a b pre)
  have inRange : tile∈List.range' 0 p.slices.toNat := by
    apply List.mem_range'_1.mpr
    exact ⟨Nat.zero_le _,by simpa using bound⟩
  have member : (tile,role)∈(List.range' 0 p.slices.toNat).flatMap
      (fun tile=>[(tile,(0:Fin 2)),(tile,(1:Fin 2))]) := by
    apply List.mem_flatMap.mpr
    refine ⟨tile,inRange,?_⟩
    fin_cases role <;> simp
  rw [←keys] at member
  obtain ⟨site,actual,equal⟩:=List.mem_map.mp member
  exact ⟨site,actual,congrArg Prod.fst equal,congrArg Prod.snd equal⟩

/-- Recover the real graph ID of a source-tagged issue from the actual
producer inventory. No issue is manufactured to satisfy a budget. -/
theorem source_copy_issue_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log) :
    ∃ issue,(w.graph e).event? issue=some (site.event p (coord p 0)) := by
  have projected : site.event p (coord p 0)∈bulkIssueEvents (e.execution.finalState (coord p 0)).events := by
    rw [inventory.issues]
    exact List.mem_map.mpr ⟨site,member,rfl⟩
  have raw : site.event p (coord p 0)∈e.execution.events :=
    (e.execution.event_mem _).mpr ⟨coord p 0,bulkIssueEvents_subset _ projected⟩
  have observed : site.event p (coord p 0)∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  exact List.mem_iff_getElem?.mp observed

#print axioms source_copy_site_for_key
#print axioms source_copy_issue_exists
end HopperMatmulParam
