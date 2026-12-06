import Kernels.HopperMatmul.DescriptorBootstrapWitnessIdentityProof
import Kernels.HopperMatmul.SourceArrivalLookupProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Exact arrival inventory of the existing two-iteration execution. Both
actual refill dispatches are inactive; no later arrive may be inserted into
a proposed opaque-object history. -/
theorem ThreadExecutionEvidence.source_arrival_points {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    sourceArrivals (runState params profile thread O steps).events=
      if producerFlag params thread then
        [sourceArrivalAt params thread 0 13,sourceArrivalAt params thread 1 16] else []:=by
  have complete : (runState params profile thread O steps).status=.exited:=by rw [trace.completedRun];rfl
  obtain ⟨entry,_⟩:=complete_entry params profile thread O steps complete
  have sameEntry : entry.ready=trace.entry:=entry.readyRun.symm.trans trace.entryRun
  have initial:=entry.source_arrivals steps complete
  rw [sameEntry] at initial
  have address:=(output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2
  rw [trace.completedRun]
  change sourceArrivals (exitState params thread trace.output.written).events=_
  rw [source_arrivals_exit,trace.output.trace.source_arrivals,address,
    trace.second.source_arrivals,trace.first.source_arrivals,initial]
  have inactive : ∀ producer : Bool,
      (refillFlag 0 params.slices && producer)=false ∧
      (refillFlag 1 params.slices && producer)=false:=by decide
  simp only [refillArrivalLog,(inactive _).1,(inactive _).2,Bool.false_eq_true,reduceIte,List.append_nil]

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem investigation_thread_source_arrivals (thread : ThreadCoord (geometry params)) :
    sourceArrivals (e.execution.finalState thread).events=
      if producerFlag params thread then
        [sourceArrivalAt params thread 0 13,sourceArrivalAt params thread 1 16] else []:=by
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread) (two thread) (tail thread)
  rw [same]
  exact trace.source_arrival_points

/-- Every actual expect-tx+arrive on the whole graph is one of the two real
producer prefill instructions, with unchanged original record metadata. -/
theorem investigation_graph_arrival_source (w : ConsistencyWitness)
    (id : Nat) (record : MBarrierRecord) (count tx : Nat) (drop noComplete : Bool) (token : Option (BitVec 64))
    (found : (w.graph e).mbarrier? id=some record)
    (operation : record.operation=.update (.arrive count drop tx noComplete) token) :
    ∃ (thread : ThreadCoord (geometry params)) (stage : Fin 2),
      producerFlag params thread=true ∧
      (w.graph e).event? id=some
        ⟨.program ⟨(geometry params).threadId thread,13+3*stage.val,0,0⟩,
          .mbarrier ⟨objectAddress params thread stage,.release,.cta,
            .update (.arrive 1 false 2304 false) none⟩⟩:=by
  have complete : e.execution.Complete:=by rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  rcases graph_mbarrier_record_shape params profile initial e w complete id record found with
    ⟨emitter,point,here,shape⟩ | completion
  · let event : Event SymbolicByte:=⟨.program point,.mbarrier record⟩
    have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
    have raw:=observed_program_event_in_execution e event point observed rfl
    obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
    have projected : (point,record)∈sourceArrivals (e.execution.finalState thread).events:=
      List.mem_filterMap.mpr ⟨event,member,by simp [event,sourceArrival?,operation]⟩
    rw [investigation_thread_source_arrivals profile initial a b pre answers two tail e same thread] at projected
    cases flag : producerFlag params thread
    · simp [flag] at projected
    · simp only [flag,reduceIte,List.mem_cons,List.not_mem_nil,or_false] at projected
      rcases projected with first | second
      · have pointEq:=congrArg Prod.fst first
        have recordEq:=congrArg Prod.snd first
        refine ⟨thread,0,flag,?_⟩
        change point=(sourceArrivalAt params thread 0 13).1 at pointEq
        change record=(sourceArrivalAt params thread 0 13).2 at recordEq
        rw [pointEq,recordEq] at here
        exact here
      · have pointEq:=congrArg Prod.fst second
        have recordEq:=congrArg Prod.snd second
        refine ⟨thread,1,flag,?_⟩
        change point=(sourceArrivalAt params thread 1 16).1 at pointEq
        change record=(sourceArrivalAt params thread 1 16).2 at recordEq
        rw [pointEq,recordEq] at here
        exact here
  · obtain ⟨bytes,updated,semantics,scope⟩:=completion
    rw [operation] at updated
    cases updated
end Actual
#print axioms ThreadExecutionEvidence.source_arrival_points
#print axioms investigation_thread_source_arrivals
#print axioms investigation_graph_arrival_source
end HopperMatmul.DescriptorBootstrap
