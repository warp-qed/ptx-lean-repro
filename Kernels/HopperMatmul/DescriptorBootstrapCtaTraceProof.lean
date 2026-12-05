import Kernels.HopperMatmul.DescriptorBootstrapAcquiringWaitProof
import Kernels.HopperMatmul.CtaSourceSynchronizationProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem compute_issue_clock_single_poll {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p thread O counter entry) (polls : snapshot.polls=2) :
    snapshot.issued.instruction=(stagePrefix counter entry 8).instruction+8:=by
  have trace:=snapshot.trace
  rw [polls] at trace
  have waited:=congrArg MachineState.instruction (wait_trace_two_step_result trace)
  change snapshot.waited.instruction=(stagePrefix counter entry 8).instruction+2 at waited
  have descriptor:=(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.1
  have evaluation:=MachineState.evalWgmma_of_data (descriptorPrefix counter snapshot.waited 5) snapshot.issued
    (geometry p) thread (memory p) O multiplySpec snapshot.data snapshot.valid
  have issued:=MachineState.evalWgmma_instruction _ _ _ _ _ _ _ evaluation
  omega

theorem ThreadExecutionEvidence.cta_clocks {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    trace.first.computed.issued.instruction+2=prefillSteps params thread+25 ∧
      trace.second.computed.issued.instruction+2=prefillSteps params thread+50:=by
  have first:=compute_issue_clock_single_poll trace.first.computed trace.poll_counts.1
  have second:=compute_issue_clock_single_poll trace.second.computed trace.poll_counts.2
  have waits:=trace.wait_clocks
  omega

/-- Exact actual CTA invocation list,including both arrival and return
projections. Existing component lemmas retain all TMA/refill effects and
prove that they introduce no extra CTA invocation. -/
theorem ThreadExecutionEvidence.cta_points {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) (returning : Bool) :
    sourceCtaPoints returning (runState params profile thread O steps).events=
      [sourceCtaPoint params thread (firstBarrierSteps params thread+1),
       sourceCtaPoint params thread (prefillSteps params thread+25),
       sourceCtaPoint params thread (prefillSteps params thread+50)]:=by
  have complete : (runState params profile thread O steps).status=.exited:=by rw [trace.completedRun];rfl
  obtain ⟨entry,actual⟩:=complete_entry params profile thread O steps complete
  have sameEntry : entry.ready=trace.entry:=entry.readyRun.symm.trans trace.entryRun
  have initialSources:=entry.source_cta_points steps complete returning
  rw [sameEntry] at initialSources
  have addressEvents:=(output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2
  rw [trace.completedRun]
  change sourceCtaPoints returning (exitState params thread trace.output.written).events=_
  rw [source_cta_points_exit,trace.output.trace.source_cta_points returning,addressEvents,
    trace.second.source_cta_points returning,trace.first.source_cta_points returning,
    initialSources,trace.cta_clocks.1,trace.cta_clocks.2]
  rfl

theorem investigation_thread_cta_points
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
    (thread : ThreadCoord (geometry params)) (returning : Bool) :
    sourceCtaPoints returning (e.execution.finalState thread).events=
      [sourceCtaPoint params thread (firstBarrierSteps params thread+1),
       sourceCtaPoint params thread (prefillSteps params thread+25),
       sourceCtaPoint params thread (prefillSteps params thread+50)]:=by
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread) (two thread) (tail thread)
  rw [same]
  exact trace.cta_points returning

#print axioms compute_issue_clock_single_poll
#print axioms ThreadExecutionEvidence.cta_clocks
#print axioms ThreadExecutionEvidence.cta_points
#print axioms investigation_thread_cta_points
end HopperMatmul.DescriptorBootstrap
