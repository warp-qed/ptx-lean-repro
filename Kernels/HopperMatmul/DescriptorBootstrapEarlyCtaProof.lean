import Common.PTX.CausalityOrderingEvidence
import Kernels.HopperMatmul.DescriptorBootstrapEarlyControlGraphProof
import Kernels.HopperMatmul.DescriptorBootstrapInitialCtaIncomingProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem investigation_early_cta_return_is_initial
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : (w.graph e).barrierReturn? id=some (point,use)) (early : point.instruction<19) :
    ∃ thread : ThreadCoord (geometry params),
      ⟨point.thread,point.instruction,0,0⟩=(sourceCtaPoint params thread (firstBarrierSteps params thread+1)).1:=by
  obtain ⟨event,here,origin,kind⟩:=(w.graph e).return_info id point use found
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point observed origin
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  have projected : (⟨point.thread,point.instruction,0,0⟩,use)∈
      sourceCtaPoints true (e.execution.finalState thread).events:=
    List.mem_filterMap.mpr ⟨event,member,by simp [sourceCta?,origin,kind]⟩
  rw [investigation_thread_cta_points profile initial a b pre answers two tail e same thread true] at projected
  simp only [List.mem_cons,List.not_mem_nil,or_false] at projected
  rcases projected with first | second | third
  · exact ⟨thread,congrArg Prod.fst first⟩
  · have clock:=congrArg (fun pair : ProgramPoint×BarrierUse=>pair.1.instruction) second
    change point.instruction=prefillSteps params thread+25 at clock
    unfold prefillSteps at clock
    cases flag : producerFlag params thread <;> simp [flag] at clock <;> omega
  · have clock:=congrArg (fun pair : ProgramPoint×BarrierUse=>pair.1.instruction) third
    change point.instruction=prefillSteps params thread+50 at clock
    unfold prefillSteps at clock
    cases flag : producerFlag params thread <;> simp [flag] at clock <;> omega

/-- Every original CTA synchronization edge preserves the real clock cut.
In particular,a later compute barrier cannot send a base path back into
initialization. The proof uses original generation matching,not list order. -/
theorem investigation_cta_edge_preserves_early
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (constraints : CausalityOrderingEvidence e w) (first last : Nat) (early : Early (w.graph e) last)
    (edge : (w.graph e).barrierSW w.barriers first last) : Early (w.graph e) first:=by
  obtain ⟨arrivalEvent,returnEvent,point,actual,use,returnUse,ha,hb,oa,ob,ka,kb,cta,resource,generation⟩:=edge
  have arrivalHere : (w.graph e).barrierArrival? first=some (point,use):=by
    simp [ExecutionGraph.barrierArrival?,ha,Event.barrierArrival?,oa,ka]
  have returnHere : (w.graph e).barrierReturn? last=some (actual,returnUse):=by
    simp [ExecutionGraph.barrierReturn?,hb,Event.barrierReturn?,ob,kb]
  obtain ⟨target,here,early⟩:=early
  have equalEvent:=Option.some.inj (here.symm.trans hb)
  subst target
  have earlyClock : actual.instruction<19:=by simpa only [earlyEvent,ob] using early
  obtain ⟨thread,normalized⟩:=investigation_early_cta_return_is_initial profile initial a b pre answers two tail e same w
    last actual returnUse returnHere earlyClock
  obtain ⟨emitter,source⟩:=investigation_initial_return_incoming_arrival profile initial a b pre answers two tail e same w
    constraints thread first last point actual use returnUse arrivalHere returnHere normalized generation
  have pointEq:=congrArg Prod.fst source
  change point=(sourceCtaPoint params emitter (firstBarrierSteps params emitter+1)).1 at pointEq
  refine ⟨arrivalEvent,ha,?_⟩
  simp only [earlyEvent,oa]
  rw [pointEq]
  change firstBarrierSteps params emitter+1<19
  unfold firstBarrierSteps
  cases flag : producerFlag params emitter <;> simp [flag]

#print axioms investigation_early_cta_return_is_initial
#print axioms investigation_cta_edge_preserves_early
end HopperMatmul.DescriptorBootstrap
