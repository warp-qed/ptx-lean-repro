import Kernels.HopperMatmulParam.SourceBulkControlLogProof
import Kernels.HopperMatmulParam.SourceGenerationBindingProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem SourceIterationTrace.map_clock
    {tripCount counter : BitVec 32} {log : List SourceIteration}
    (trace : SourceIterationTrace tripCount counter log) (f : Nat → Nat) :
    SourceIterationTrace tripCount counter (log.map (fun iteration=>(iteration.1,f iteration.2))) := by
  induction trace with
  | finish counter instruction exit=>exact .finish counter (f instruction) exit
  | advance counter instruction again tail ih=>exact .advance counter (f instruction) again ih

/-- A tile number, an A/B role, and the actual issuing instruction clock.
The source arrive clock precedes its two actual TMA issues by one/two. -/
abbrev SourceCopySite := Nat×(Fin 2×Nat)

def generationCopySiteLog (p : Params) (thread : ThreadCoord (geometry p))
    (tripCount : BitVec 32) (log : List SourceIteration) : List SourceCopySite :=
  (generationArrivalLog p thread tripCount
    (log.map (fun iteration=>(iteration.1,iteration.2+6)))).flatMap (fun entry=>
      [(entry.1,(0,entry.2.1.instruction+1)),(entry.1,(1,entry.2.1.instruction+2))])

def SourceCopySite.event (p : Params) (thread : ThreadCoord (geometry p))
    (site : SourceCopySite) : Event SymbolicByte :=
  sourceCopyIssueAt p thread (generationStage site.1) site.2.1 site.2.2

theorem generation_copy_site_keys
    (p : Params) (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32)
    (log : List SourceIteration) (trace : SourceIterationTrace tripCount 0 log)
    (positive : 2≤tripCount.toNat) (range : tripCount.toNat≤2^27) :
    (generationCopySiteLog p thread tripCount log).map (fun site=>(site.1,site.2.1))=
      (List.range' 0 tripCount.toNat).flatMap (fun tile=>[(tile,(0:Fin 2)),(tile,(1:Fin 2))]) := by
  have exactGenerations:=generation_arrival_log_exact p thread tripCount
    (log.map (fun iteration=>(iteration.1,iteration.2+6)))
    (trace.map_clock (fun clock=>clock+6)) positive range
  rw [←exactGenerations]
  simp only [generationCopySiteLog,List.map_flatMap,List.flatMap_map,Function.comp_def,
    List.map_cons,List.map_nil]

/-- Erasure yields the exact producer source inventory. Generation tags
cannot be selected independently of actual issue clocks and roles. -/
theorem generation_copy_site_erasure
    (p : Params) (thread : ThreadCoord (geometry p)) (tripCount : BitVec 32)
    (log : List SourceIteration) (producer : producerFlag p thread=true) :
    (generationCopySiteLog p thread tripCount log).map (SourceCopySite.event p thread)=
      prefillCopyIssueLog p thread++
        log.flatMap (refillCopyIssueLog p thread tripCount true) := by
  unfold generationCopySiteLog generationArrivalLog
  simp only [List.flatMap_append,List.map_append,List.map_flatMap,
    List.flatMap_cons,List.flatMap_nil,List.map_cons,List.map_nil,List.append_nil]
  simp only [SourceCopySite.event,sourceArrivalAt,ProgramPoint.instruction,
    generationStage,prefillCopyIssueLog,producer,ite_true]
  congr 1
  induction log with
  | nil=>rfl
  | cons iteration rest ih=>
    simp only [List.filterMap_map,Function.comp_def] at ih
    cases flag : refillFlag iteration.1 tripCount
    · simp [List.filterMap_cons,flag,refillCopyIssueLog,ih]
    · have stage :
          generationStage (iteration.1.toNat+2)=stageIndex iteration.1 := by
        apply Fin.ext
        simp [generationStage,stageIndex,Nat.add_mod]
      simp [List.filterMap_cons,flag,refillCopyIssueLog,SourceCopySite.event,
        sourceArrivalAt,stage,stageIndex,ih,Nat.add_assoc]
      simpa only [stageIndex] using ih

#print axioms SourceIterationTrace.map_clock
#print axioms generation_copy_site_keys
#print axioms generation_copy_site_erasure
end HopperMatmulParam
