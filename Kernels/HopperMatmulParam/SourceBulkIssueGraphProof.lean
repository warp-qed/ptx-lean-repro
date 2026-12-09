import Common.Proof.Execution.Collectives.AsyncIssueIncomingRules
import Common.Proof.Execution.Collectives.WgmmaObservedEventRules
import Kernels.HopperMatmulParam.SourceCopyGenerationProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem graph_nonproducer_bulk_issue_inventory_empty
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (producer : producerFlag p thread=false) :
    bulkIssueEvents (e.execution.finalState thread).events=[] := by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  obtain ⟨log,trace,actual,issues,cta⟩:=snapshot.source_bulk_control_log a b pre
  change bulkIssueEvents (runState p profile initial thread
    (e.execution.oracle thread) (e.execution.steps thread)).events=_
  rw [snapshot.completedRun,issues]
  simp [prefillCopyIssueLog,refillCopyIssueLog,producer]

/-- A single producer inventory covers every real mbarrier-owned issue in
the complete observed graph. No extra issue can supply missing transaction
credits, and the tile/role/clock annotations erase to actual events. -/
theorem graph_all_bulk_issues_in_source_inventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0))) :
    ∃ log : List SourceIteration,
      SourceIterationTrace p.slices 0 log ∧
      (∀ iteration∈log,SourceMapControlIteration p initial profile (coord p 0)
        (e.execution.oracle (coord p 0)) p.slices true iteration) ∧
      (sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
        [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
          log.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2)) ∧
      (bulkIssueEvents (e.execution.finalState (coord p 0)).events=
        (generationCopySiteLog p (coord p 0) p.slices log).map
          (SourceCopySite.event p (coord p 0))) ∧
      ∀ id point record address bytes,
        (w.graph e).asyncIssue? id=some (point,record) →
        record.completion=.mbarrier address bytes →
        ∃ site∈generationCopySiteLog p (coord p 0) p.slices log,
          (w.graph e).event? id=some (site.event p (coord p 0)) := by
  obtain ⟨log,trace,actual,issues,cta⟩:=snapshot.source_bulk_control_log a b pre
  have trip:=snapshot.entry.fixed_inputs p initial profile a b pre (coord p 0)
    (e.execution.oracle (coord p 0))
  have tripEq : snapshot.entry.tripCount=p.slices:=trip.2.2.2
  have producer : producerFlag p (coord p 0)=true :=
    (producer_iff_thread_zero p (coord p 0)).mpr rfl
  have inventory : bulkIssueEvents (e.execution.finalState (coord p 0)).events=
      (generationCopySiteLog p (coord p 0) p.slices log).map
        (SourceCopySite.event p (coord p 0)) := by
    change bulkIssueEvents (runState p profile initial (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0))).events=_
    rw [snapshot.completedRun,issues,tripEq]
    rw [generation_copy_site_erasure p (coord p 0) p.slices log producer]
    rw [producer]
  have sourceActual :
      ∀ iteration∈log,SourceMapControlIteration p initial profile (coord p 0)
        (e.execution.oracle (coord p 0)) p.slices true iteration := by
    simpa only [tripEq,producer] using actual
  have sourceCTA : sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
      [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
        log.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2) := by
    change sourceCtaPoints false (runState p profile initial (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0))).events=_
    rw [snapshot.completedRun,cta false,
      snapshot.entry.source_cta_points a b pre (e.execution.steps (coord p 0)) (complete (coord p 0)) false]
  refine ⟨log,by simpa only [tripEq] using trace,sourceActual,sourceCTA,inventory,?_⟩
  intro id point record address bytes found completion
  let event : Event SymbolicByte:=⟨.program point,.asyncIssue record⟩
  have here : (w.graph e).event? id=some event :=
    (w.graph e).event_of_async_issue id point record found
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  have projected : event∈bulkIssueEvents (e.execution.finalState thread).events :=
    List.mem_filterMap.mpr ⟨event,member,by simp [event,Event.bulkIssueOnly?,completion]⟩
  have issuingProducer : producerFlag p thread=true := by
    cases flag : producerFlag p thread
    · rw [graph_nonproducer_bulk_issue_inventory_empty p profile initial a b pre e complete thread flag]
        at projected
      cases projected
    · rfl
  have sameThread : thread=coord p 0 :=
    (geometry p).threadId_injective (producer_thread_id p thread issuingProducer)
  subst thread
  rw [inventory] at projected
  obtain ⟨site,siteMember,equal⟩:=List.mem_map.mp projected
  exact ⟨site,siteMember,by simpa only [equal] using here⟩

#print axioms graph_nonproducer_bulk_issue_inventory_empty
#print axioms graph_all_bulk_issues_in_source_inventory
end HopperMatmulParam
