import Kernels.HopperMatmul.DescriptorBootstrapRankMBarrierProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticCtaUnifiedClock (generation : Fin 3) : Nat:=
  if generation.val=0 then 11 else if generation.val=1 then 43 else 68

theorem diagnostic_cta_normalized_clock (thread : ThreadCoord (geometry params)) (generation : Fin 3) :
    diagnosticNormalizedClock (diagnosticCtaPoint thread generation).thread
      (diagnosticCtaPoint thread generation).instruction=diagnosticCtaUnifiedClock generation:=by
  fin_cases generation <;> cases flag : producerFlag params thread <;>
    simp [diagnosticCtaPoint,sourceCtaPoint,diagnosticCtaUnifiedClock,firstBarrierSteps,prefillSteps,
      diagnosticNormalizedClock_thread,flag]

theorem diagnostic_cta_return_normalized_clock (point : ProgramPoint)
    (thread : ThreadCoord (geometry params)) (generation : Fin 3)
    (normalized : ⟨point.thread,point.instruction,0,0⟩=diagnosticCtaPoint thread generation) :
    diagnosticNormalizedClock point.thread point.instruction=diagnosticCtaUnifiedClock generation:=by
  have clocks:=congrArg (fun actual : ProgramPoint=>diagnosticNormalizedClock actual.thread actual.instruction) normalized
  exact clocks.trans (diagnostic_cta_normalized_clock thread generation)

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- Across different producer/consumer counters,the ACTUAL same-invocation
arrival and return have one aligned instruction rank and phases0/1. This
checks existing CTA SW without adding any order between thread enumerations. -/
theorem investigation_cta_sw_rank_strict (first last : Nat)
    (edge : (diagnosticGraph e).barrierSW (diagnosticHistoryWitness e).barriers first last) :
    DiagnosticRankBefore (diagnosticGraphScore (diagnosticGraph e) first) (diagnosticGraphScore (diagnosticGraph e) last):=by
  obtain ⟨eventA,eventB,point,actual,useA,useB,hereA,hereB,originA,originB,kindA,kindB,cta,resource,generation⟩:=edge
  have firstArrival : (diagnosticGraph e).barrierArrival? first=some (point,useA):=by
    simp [ExecutionGraph.barrierArrival?,hereA,Event.barrierArrival?,originA,kindA]
  have lastReturn : (diagnosticGraph e).barrierReturn? last=some (actual,useB):=by
    simp [ExecutionGraph.barrierReturn?,hereB,Event.barrierReturn?,originB,kindB]
  obtain ⟨threadA,generationA,pointEq,useEq,generationEqA⟩:=
    diagnostic_cta_arrival_data profile initial a b pre answers two tail e same
      (diagnosticMBarrierMatching (diagnosticGraph e)) first point useA firstArrival
  obtain ⟨threadB,generationB,normalized,slot,phase,useBEq,generationEqB⟩:=
    diagnostic_cta_return_data profile initial a b pre answers two tail e same
      (diagnosticMBarrierMatching (diagnosticGraph e)) last actual useB lastReturn
  have generations : generationA=generationB:=Fin.ext
    (generationEqA.symm.trans (generation.trans generationEqB))
  have firstPoint : (diagnosticGraph e).programPoint first=some point:=by
    simp [ExecutionGraph.programPoint,hereA,Event.programPoint,originA,EventOrigin.programPoint]
  have lastPoint : (diagnosticGraph e).programPoint last=some actual:=by
    simp [ExecutionGraph.programPoint,hereB,Event.programPoint,originB,EventOrigin.programPoint]
  rw [diagnostic_graph_program_score (diagnosticGraph e) first point firstPoint,
    diagnostic_graph_program_score (diagnosticGraph e) last actual lastPoint,pointEq]
  change DiagnosticRankBefore
    (diagnosticNormalizedClock (diagnosticCtaPoint threadA generationA).thread
      (diagnosticCtaPoint threadA generationA).instruction,1,0)
    (diagnosticNormalizedClock actual.thread actual.instruction,1,actual.phase)
  rw [diagnostic_cta_normalized_clock,
    diagnostic_cta_return_normalized_clock actual threadB generationB normalized,
    generations,phase]
  exact Or.inr ⟨rfl,Or.inr ⟨rfl,by change (0:Nat)<1;omega⟩⟩
end Actual

#print axioms diagnostic_cta_normalized_clock
#print axioms diagnostic_cta_return_normalized_clock
#print axioms investigation_cta_sw_rank_strict
end HopperMatmul.DescriptorBootstrap
