import Common.PTX.CausalityProtocolEvidence
import Kernels.HopperMatmul.DescriptorBootstrapCtaTraceProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- An incoming CTA edge into the actual initial return must come from the
other thread's actual initial arrival. This follows from original generation
alignment and uniqueArrival; generation labels need not be dense. -/
theorem investigation_initial_return_incoming_arrival
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (constraints : CausalityProtocolEvidence e w)
    (thread : ThreadCoord (geometry params)) (arrival ret : Nat)
    (point actual : ProgramPoint) (use returnUse : BarrierUse)
    (arrivalHere : (w.graph e).barrierArrival? arrival=some (point,use))
    (returnHere : (w.graph e).barrierReturn? ret=some (actual,returnUse))
    (normalized : ⟨actual.thread,actual.instruction,0,0⟩=
      (sourceCtaPoint params thread (firstBarrierSteps params thread+1)).1)
    (sameGeneration : w.barriers.generation arrival=w.barriers.generation ret) :
    ∃ emitter : ThreadCoord (geometry params),
      (point,use)=sourceCtaPoint params emitter (firstBarrierSteps params emitter+1):=by
  have complete : e.execution.Complete:=by
    rw [same]
    exact (investigation_execution_complete profile initial a b pre answers two tail).1
  obtain ⟨emitter,emitterEq,member⟩:=graph_cta_arrival_in_source_thread params profile initial e w
    complete arrival point use arrivalHere
  let initialA:=sourceCtaPoint params emitter (firstBarrierSteps params emitter+1)
  let initialB:=sourceCtaPoint params thread (firstBarrierSteps params thread+1)
  have sourcesA:=investigation_thread_cta_points profile initial a b pre answers two tail e same emitter false
  have sourcesB:=investigation_thread_cta_points profile initial a b pre answers two tail e same thread false
  have firstA : (sourceCtaPoints false (e.execution.finalState emitter).events)[0]?=some initialA:=by rw [sourcesA];rfl
  have firstB : (sourceCtaPoints false (e.execution.finalState thread).events)[0]?=some initialB:=by rw [sourcesB];rfl
  have generationEq:=graph_cta_generations_at_same_source_ordinal params profile initial e w constraints complete
    source_admitted emitter thread 0 initialA.1 initialB.1 initialA.2 initialB.2 firstA firstB
  obtain ⟨expected,expectedHere⟩:=source_cta_point_has_graph_arrival params profile initial e w
    emitter initialA.1 initialA.2 (List.mem_iff_getElem?.mpr ⟨0,firstA⟩)
  obtain ⟨slot,phase,own,ownHere,ownGeneration⟩:=constraints.barriers.pairedReturn ret actual returnUse returnHere
  rw [normalized] at ownHere
  have ownPointGeneration:=cta_point_generation_of_arrival (w.graph e) w.barriers constraints.programPoints
    own initialB.1 returnUse ownHere
  have expectedPointGeneration:=cta_point_generation_of_arrival (w.graph e) w.barriers constraints.programPoints
    expected initialA.1 initialA.2 expectedHere
  have expectedGeneration : w.barriers.generation expected=w.barriers.generation ret:=
    expectedPointGeneration.symm.trans (generationEq.trans (ownPointGeneration.trans ownGeneration))
  have metadata:=complete_source_cta_metadata params profile emitter (e.execution.oracle emitter)
    (e.execution.steps emitter) (complete emitter) false point use member
  have equalId:=constraints.barriers.uniqueArrival arrival expected point initialA.1 use initialA.2
    arrivalHere expectedHere emitterEq (by rw [metadata.2.2.2];rfl) (sameGeneration.trans expectedGeneration.symm)
  rw [equalId,expectedHere] at arrivalHere
  exact ⟨emitter,Option.some.inj arrivalHere.symm⟩

#print axioms investigation_initial_return_incoming_arrival
end HopperMatmul.DescriptorBootstrap
