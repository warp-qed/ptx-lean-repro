import Kernels.HopperMatmul.DescriptorBootstrapWgmmaLayoutProof
import Common.PTX.WgmmaActualOperandRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Source provenance only, retaining the actual evaluator data and the
actual emitted prefix's inclusion in its complete source thread. -/
def SourceWgmmaDataProperty (thread : ThreadCoord (geometry params)) (O : Oracle)
    (events : List (Event SymbolicByte)) : WgmmaIssueProperty:=fun point n record=>
  ∃ (state next : MachineState) (data : MachineState.WgmmaData multiplySpec),
    point=⟨(geometry params).threadId thread,state.instruction,0,0⟩ ∧
    HEq record (data.record state) ∧ data.Valid state next (geometry params) thread (memory params) O ∧
    next.events⊆events

theorem ThreadExecutionEvidence.wgmma_data_sources {profile : MachineProfile}
    {thread : ThreadCoord (geometry params)} {O : Oracle}
    (trace : ThreadExecutionEvidence profile thread O (exitSteps thread)) :
    WgmmaPropertyState (SourceWgmmaDataProperty thread O (runState params profile thread O (exitSteps thread)).events)
      (runState params profile thread O (exitSteps thread)):=by
  let P:=SourceWgmmaDataProperty thread O (runState params profile thread O (exitSteps thread)).events
  have complete : (runState params profile thread O (exitSteps thread)).status=.exited:=by rw [trace.completedRun];rfl
  obtain ⟨entry,_⟩:=complete_entry params profile thread O (exitSteps thread) complete
  have sameEntry : entry.ready=trace.entry:=entry.readyRun.symm.trans trace.entryRun
  have empty:=entry.source_wgmma_points (exitSteps thread) complete
  rw [sameEntry] at empty
  have before : WgmmaPropertyState P trace.entry:=by
    intro event member point n record equal
    have projected : point∈sourceWgmmaPoints trace.entry.events:=
      List.mem_filterMap.mpr ⟨event,member,by simp [sourceWgmmaPoint?,equal]⟩
    rw [empty] at projected
    cases projected
  have firstBound : prefillSteps params thread+6+8+trace.first.computed.polls+5+1 ≤ exitSteps thread:=by
    rw [trace.poll_counts.1]
    cases flag : producerFlag params thread <;> simp [prefillSteps,exitSteps,flag]
  have secondBound : prefillSteps params thread+6+25+8+trace.second.computed.polls+5+1 ≤ exitSteps thread:=by
    rw [trace.poll_counts.2]
    cases flag : producerFlag params thread <;> simp [prefillSteps,exitSteps,flag]
  have firstSubset : trace.first.computed.issued.events⊆(runState params profile thread O (exitSteps thread)).events:=by
    intro event member
    have prefixMember : event∈(runState params profile thread O
        (prefillSteps params thread+6+8+trace.first.computed.polls+5+1)).events:=by
      rw [trace.first.computeRun.issuedRun]
      exact member
    exact MachineState.run_event_mem_of_le program (geometry params) thread profile (memory params) O source_admitted
      _ _ firstBound event prefixMember
  have secondSubset : trace.second.computed.issued.events⊆(runState params profile thread O (exitSteps thread)).events:=by
    intro event member
    have prefixMember : event∈(runState params profile thread O
        (prefillSteps params thread+6+25+8+trace.second.computed.polls+5+1)).events:=by
      rw [trace.second.computeRun.issuedRun]
      exact member
    exact MachineState.run_event_mem_of_le program (geometry params) thread profile (memory params) O source_admitted
      _ _ secondBound event prefixMember
  have first:=trace.first.issue_property before (by
    exact ⟨_,_,trace.first.computed.data,rfl,HEq.rfl,trace.first.computed.valid,firstSubset⟩)
  have second:=trace.second.issue_property first (by
    exact ⟨_,_,trace.second.computed.data,rfl,HEq.rfl,trace.second.computed.valid,secondSubset⟩)
  have address:=issue_property_of_events_equal trace.second.final
    (outputPrefix (threadWord params thread) params.c trace.second.final 9)
    (output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2 second
  have written:=trace.output.trace.issue_property address
  change WgmmaPropertyState P (runState params profile thread O (exitSteps thread))
  rw [trace.completedRun]
  exact issue_property_exit params thread trace.output.written written

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- Bind any graph WGMMA operation to its ACTUAL successful evaluator and
all its retained input/issue events, with no collective/result assumption. -/
theorem investigation_wgmma_source_data (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩)) :
    ∃ (thread : ThreadCoord (geometry params)) (state next : MachineState)
      (data : MachineState.WgmmaData multiplySpec),
      point=⟨(geometry params).threadId thread,state.instruction,0,0⟩ ∧
      HEq record (data.record state) ∧
      data.Valid state next (geometry params) thread (memory params) (e.execution.oracle thread) ∧
      next.events⊆e.events:=by
  let event : Event SymbolicByte:=⟨.program point,.wgmmaIssue n record⟩
  have here:=(w.graph e).event_of_wgmma_issue id point n record found
  have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point member rfl
  obtain ⟨thread,threadMember⟩:=(e.execution.event_mem event).mp raw
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread) (two thread) (tail thread)
  have property : WgmmaPropertyState
      (SourceWgmmaDataProperty thread (e.execution.oracle thread) (e.execution.finalState thread).events)
      (e.execution.finalState thread):=by
    rw [same]
    exact trace.wgmma_data_sources
  obtain ⟨state,next,data,pointEq,recordEq,valid,subset⟩:=property event threadMember point n record rfl
  refine ⟨thread,state,next,data,pointEq,recordEq,valid,?_⟩
  intro actual inNext
  have inRaw : actual∈e.execution.events:=(e.execution.event_mem actual).mpr ⟨thread,subset inNext⟩
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
  exact Or.inl (Or.inl (Or.inr inRaw))
end Actual

#print axioms ThreadExecutionEvidence.wgmma_data_sources
#print axioms investigation_wgmma_source_data
end HopperMatmul.DescriptorBootstrap
