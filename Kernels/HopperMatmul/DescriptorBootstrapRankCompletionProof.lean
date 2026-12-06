import Kernels.HopperMatmul.DescriptorBootstrapRankBoundaryBaseProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- All FOUR original single-launch API completion cases. Bounds are derived
from this candidate's actual source run, including every async issue owner.
No additional BC edge, observation value or result witness is introduced. -/
theorem investigation_completion_sw_rank_strict (w : ConsistencyWitness) (first last : Nat)
    (edge : (w.graph e).completionSW first last) :
    DiagnosticRankBefore (diagnosticGraphScore (w.graph e) first) (diagnosticGraphScore (w.graph e) last):=by
  rcases edge with exitEnd | endObserve | startThread | asyncEnd
  · obtain ⟨eventA,eventB,point,launch,hereA,hereB,originA,kindA,originB,kindB,launchEq⟩:=exitEnd
    have pointHere : (w.graph e).programPoint first=some point:=by
      simp [ExecutionGraph.programPoint,hereA,Event.programPoint,originA,EventOrigin.programPoint]
    have bounded:=investigation_program_clock_bound profile initial a b pre answers two tail e same w first point pointHere
    rw [diagnostic_graph_program_score (w.graph e) first point pointHere,
      diagnostic_boundary_end_score (w.graph e) last eventB launch hereB originB kindB]
    exact Or.inl bounded
  · obtain ⟨eventA,eventB,launch,address,hereA,hereB,originA,kindA,originB,memoryHere⟩:=endObserve
    rw [diagnostic_boundary_end_score (w.graph e) first eventA launch hereA originA kindA,
      diagnostic_observer_score (w.graph e) last eventB launch address hereB originB]
    exact Or.inl (by change (1000:Nat)<1001;omega)
  · obtain ⟨eventA,eventB,point,launch,hereA,hereB,originA,kindA,originB,kindB,launchEq⟩:=startThread
    have pointHere : (w.graph e).programPoint last=some point:=by
      simp [ExecutionGraph.programPoint,hereB,Event.programPoint,originB,EventOrigin.programPoint]
    rw [diagnostic_boundary_start_score (w.graph e) first eventA launch hereA originA kindA,
      diagnostic_graph_program_score (w.graph e) last point pointHere]
    unfold DiagnosticRankBefore
    by_cases positive : 0 < diagnosticNormalizedClock point.thread point.instruction
    · exact Or.inl positive
    · exact Or.inr ⟨by omega,Or.inl (by change (0:Nat)<1;omega)⟩
  · obtain ⟨eventA,eventB,thread,instruction,agent,slot,launch,hereA,hereB,originA,originB,kindB,launchEq⟩:=asyncEnd
    have complete : e.execution.Complete:=by
      rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
    have identities:=observed_async_identities params profile initial e complete w
    obtain ⟨issue,effect⟩:=identities.knownEffect first eventA (⟨thread,instruction,agent⟩:AsyncIdentity)
      hereA (by simp [originA,EventOrigin.asyncIdentity?])
    obtain ⟨point,record,event,issueHere,effectHere,identity⟩:=effect
    have owned : (w.graph e).asyncEffectOf issue first:=⟨point,record,event,issueHere,effectHere,identity⟩
    have owner:=identities.issueOwner issue point record issueHere
    have actualIssue:=(w.graph e).event_of_async_issue issue point record issueHere
    have pointHere : (w.graph e).programPoint issue=some point:=by
      simp [ExecutionGraph.programPoint,actualIssue,Event.programPoint,EventOrigin.programPoint]
    have bounded:=investigation_program_clock_bound profile initial a b pre answers two tail e same w issue point pointHere
    rw [diagnostic_async_effect_score (w.graph e) issue first point record point.thread point.instruction
      issueHere owner.1 owner.2 owned,
      diagnostic_boundary_end_score (w.graph e) last eventB launch hereB originB kindB]
    exact Or.inl bounded
end Actual

#print axioms investigation_completion_sw_rank_strict
end HopperMatmul.DescriptorBootstrap
