import Kernels.HopperMatmulParam.SourceCopyClockOrderProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Any non-prefill copy tag comes from a real enabled refill iteration in
the SAME source log. Its tile number and role-dependent issue clock are
recovered from that record, rather than chosen by a phase witness. -/
theorem source_copy_site_refill
    (p : Params) (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32)
    (log : List SourceIteration) (site : SourceCopySite)
    (member : site∈generationCopySiteLog p thread tripCount log)
    (later : 2≤site.1) :
    ∃ (counter : BitVec 32) (clock : Nat),
      (counter,clock)∈log ∧ refillFlag counter tripCount=true ∧
      site.1=counter.toNat+2 ∧ site.2.2=clock+7+site.2.1.val := by
  obtain ⟨entry,entryMember,oneOfTwo⟩:=List.mem_flatMap.mp member
  have fields : site.1=entry.1 ∧
      site.2.2=entry.2.1.instruction+1+site.2.1.val := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at oneOfTwo
    rcases oneOfTwo with rfl | rfl <;> exact ⟨rfl,rfl⟩
  have entryLater : 2≤entry.1 := by simpa only [fields.1] using later
  simp only [generationArrivalLog,List.mem_append,List.mem_cons,List.not_mem_nil,or_false]
    at entryMember
  rcases entryMember with (equal | equal) | refill
  · subst entry
    omega
  · subst entry
    omega
  · obtain ⟨shifted,inShifted,selected⟩:=List.mem_filterMap.mp refill
    obtain ⟨iteration,inLog,shiftedEq⟩:=List.mem_map.mp inShifted
    subst shifted
    by_cases enabled : refillFlag iteration.1 tripCount=true
    · simp only [enabled,ite_true] at selected
      have equal:=Option.some.inj selected
      subst entry
      refine ⟨iteration.1,iteration.2,inLog,enabled,fields.1,?_⟩
      have clock:=fields.2
      change site.2.2=(iteration.2+6)+1+site.2.1.val at clock
      omega
    · simp [enabled] at selected

#print axioms source_copy_site_refill
end HopperMatmulParam
