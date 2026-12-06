import Kernels.HopperMatmul.DescriptorBootstrapMBarrierSerializationProof
import Kernels.HopperMatmul.SourceWgmmaLookupProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticWgmmaClock (thread : ThreadCoord (geometry params)) (stage : Fin 2) : Nat:=
  prefillSteps params thread+22+25*stage.val

def diagnosticWgmmaPoint (thread : ThreadCoord (geometry params)) (stage : Fin 2) : ProgramPoint:=
  ⟨(geometry params).threadId thread,diagnosticWgmmaClock thread stage,0,0⟩

/-- Derived from this actual wait trace; no fixed global polling restriction
is imposed on the model. -/
theorem compute_input_clock_single_success {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState} (snapshot : ComputeSnapshot p thread O counter entry)
    (polls : snapshot.polls=2) :
    (descriptorPrefix counter snapshot.waited 5).instruction=(stagePrefix counter entry 8).instruction+7:=by
  have trace:=snapshot.trace
  rw [polls] at trace
  have waited:=congrArg MachineState.instruction (wait_trace_two_step_result trace)
  change snapshot.waited.instruction=(stagePrefix counter entry 8).instruction+2 at waited
  rw [(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.1,waited]

theorem ThreadExecutionEvidence.wgmma_clocks {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    (descriptorPrefix 0 trace.first.computed.waited 5).instruction=diagnosticWgmmaClock thread 0 ∧
    (descriptorPrefix 1 trace.second.computed.waited 5).instruction=diagnosticWgmmaClock thread 1:=by
  have first:=compute_input_clock_single_success trace.first.computed trace.poll_counts.1
  have second:=compute_input_clock_single_success trace.second.computed trace.poll_counts.2
  rw [trace.wait_clocks.1] at first
  rw [trace.wait_clocks.2] at second
  constructor
  · simpa [diagnosticWgmmaClock,Nat.add_assoc] using first
  · simpa [diagnosticWgmmaClock,Nat.add_assoc] using second

/-- Exactly two real WGMMA source points in EVERY complete source thread of
this candidate, through both actual iterations, final stores and ret. -/
theorem ThreadExecutionEvidence.wgmma_points {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    sourceWgmmaPoints (runState params profile thread O steps).events=
      [diagnosticWgmmaPoint thread 0,diagnosticWgmmaPoint thread 1]:=by
  have complete : (runState params profile thread O steps).status=.exited:=by rw [trace.completedRun];rfl
  obtain ⟨entry,_⟩:=complete_entry params profile thread O steps complete
  have sameEntry : entry.ready=trace.entry:=entry.readyRun.symm.trans trace.entryRun
  have initial:=entry.source_wgmma_points steps complete
  rw [sameEntry] at initial
  have address:=(output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2
  rw [trace.completedRun]
  change sourceWgmmaPoints (exitState params thread trace.output.written).events=_
  rw [source_wgmma_points_exit,trace.output.trace.source_wgmma_points,address,
    trace.second.source_wgmma_points,trace.first.source_wgmma_points,initial]
  simp only [sourceComputePoint,trace.wgmma_clocks.1,trace.wgmma_clocks.2,List.nil_append,List.singleton_append]
  rfl

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem investigation_thread_wgmma_points (thread : ThreadCoord (geometry params)) :
    sourceWgmmaPoints (e.execution.finalState thread).events=
      [diagnosticWgmmaPoint thread 0,diagnosticWgmmaPoint thread 1]:=by
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread) (two thread) (tail thread)
  rw [same]
  exact trace.wgmma_points
end Actual

#print axioms compute_input_clock_single_success
#print axioms ThreadExecutionEvidence.wgmma_clocks
#print axioms ThreadExecutionEvidence.wgmma_points
#print axioms investigation_thread_wgmma_points
end HopperMatmul.DescriptorBootstrap
