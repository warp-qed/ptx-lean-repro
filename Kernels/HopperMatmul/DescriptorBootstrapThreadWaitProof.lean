import Kernels.HopperMatmul.Proof
import Kernels.HopperMatmul.DescriptorBootstrapWaitListRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def ThreadExecutionEvidence.waitEvents {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) : List (Event SymbolicByte):=
  [successfulAcquireEvent params thread 0 (stagePrefix 0 trace.entry 8).instruction,
   successfulAcquireEvent params thread 1 (stagePrefix 1 trace.first.final 8).instruction]

theorem ThreadExecutionEvidence.poll_counts {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    trace.first.computed.polls=2 ∧ trace.second.computed.polls=2:=by
  have first:=trace.firstSteps
  have second:=trace.secondSteps
  change (8+trace.first.computed.polls+5+1+3)+refillTotalSteps 0 params.slices (producerFlag params thread)+3=25 at first
  change (8+trace.second.computed.polls+5+1+3)+refillTotalSteps 1 params.slices (producerFlag params thread)+3=25 at second
  have counts : ∀ producer : Bool,refillTotalSteps 0 params.slices producer=3 ∧ refillTotalSteps 1 params.slices producer=3:=by decide
  rw [(counts _).1] at first
  rw [(counts _).2] at second
  omega

/-- Exhaustive program-wait coverage of one complete actual source thread.
There are no additional early,failed,refill or output waits. The list is a
proof projection of the run,not an allowed-execution restriction. -/
theorem ThreadExecutionEvidence.program_wait_list {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    ProgramWaitListState trace.waitEvents (runState params profile thread O steps):=by
  have complete : (runState params profile thread O steps).status=.exited:=by
    rw [trace.completedRun]
    rfl
  have noWait:=complete_entry_no_program_wait params profile thread O steps complete
  rw [trace.entryRun] at noWait
  have before:=no_wait_implies_wait_list trace.waitEvents trace.entry noWait
  have inactive : ∀ producer : Bool,(refillFlag 0 params.slices && producer)=false ∧
      (refillFlag 1 params.slices && producer)=false:=by decide
  have first:=iteration_program_wait_list_inactive trace.first trace.waitEvents (inactive _).1 trace.poll_counts.1 before (by
    exact List.mem_cons_self)
  have second:=iteration_program_wait_list_inactive trace.second trace.waitEvents (inactive _).2 trace.poll_counts.2 first (by
    exact List.mem_cons_of_mem _ (List.mem_singleton_self _))
  have address:=control_property_of_events_equal trace.second.final
    (outputPrefix (threadWord params thread) params.c trace.second.final 9)
    (output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2 second
  have written:=store_program_wait_list trace.output.trace trace.waitEvents address
  have final:=program_wait_list_exit params thread trace.output.written trace.waitEvents written
  rw [trace.completedRun]
  exact final

/-- Both actual polls have a single successful wait. Their dynamic clocks
come from actual runState counters for every producer/consumer thread. -/
theorem ThreadExecutionEvidence.wait_clocks {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    (stagePrefix 0 trace.entry 8).instruction=prefillSteps params thread+15 ∧
      (stagePrefix 1 trace.first.final 8).instruction=prefillSteps params thread+40:=by
  have firstFrame:=stage_frame 0 trace.entry 8 (by decide)
  have firstControl:=trace.first.computed.trace.control (by rw [firstFrame.1,trace.entryPC])
  have firstRunning : trace.first.computed.waited.status=.running:=
    firstControl.2.trans (firstFrame.2.1.trans trace.entryRunning)
  have firstClock:=MachineState.run_instruction_of_running program (geometry params) thread profile (memory params) O
    source_admitted (prefillSteps params thread+6+8+trace.first.computed.polls) (by
      change (runState params profile thread O _).status=.running
      rw [trace.first.computeRun.waitedRun]
      exact firstRunning)
  change (runState params profile thread O _).instruction=_ at firstClock
  rw [trace.first.computeRun.waitedRun,trace.poll_counts.1] at firstClock
  have firstTrace:=trace.first.computed.trace
  rw [trace.poll_counts.1] at firstTrace
  have firstResult:=congrArg MachineState.instruction (wait_trace_two_step_result firstTrace)
  change trace.first.computed.waited.instruction=(stagePrefix 0 trace.entry 8).instruction+2 at firstResult
  have secondFrame:=stage_frame 1 trace.first.final 8 (by decide)
  have secondControl:=trace.second.computed.trace.control (by rw [secondFrame.1,trace.firstPC])
  have secondRunning : trace.second.computed.waited.status=.running:=
    secondControl.2.trans (secondFrame.2.1.trans trace.firstRunning)
  have secondClock:=MachineState.run_instruction_of_running program (geometry params) thread profile (memory params) O
    source_admitted (prefillSteps params thread+6+25+8+trace.second.computed.polls) (by
      change (runState params profile thread O _).status=.running
      rw [trace.second.computeRun.waitedRun]
      exact secondRunning)
  change (runState params profile thread O _).instruction=_ at secondClock
  rw [trace.second.computeRun.waitedRun,trace.poll_counts.2] at secondClock
  have secondTrace:=trace.second.computed.trace
  rw [trace.poll_counts.2] at secondTrace
  have secondResult:=congrArg MachineState.instruction (wait_trace_two_step_result secondTrace)
  change trace.second.computed.waited.instruction=(stagePrefix 1 trace.first.final 8).instruction+2 at secondResult
  omega

theorem ThreadExecutionEvidence.wait_events_clocks {profile : MachineProfile} {thread : ThreadCoord (geometry params)}
    {O : Oracle} {steps : Nat} (trace : ThreadExecutionEvidence profile thread O steps) :
    trace.waitEvents=[successfulAcquireEvent params thread 0 (prefillSteps params thread+15),
      successfulAcquireEvent params thread 1 (prefillSteps params thread+40)]:=by
  unfold ThreadExecutionEvidence.waitEvents
  rw [trace.wait_clocks.1,trace.wait_clocks.2]

#print axioms ThreadExecutionEvidence.poll_counts
#print axioms ThreadExecutionEvidence.program_wait_list
#print axioms ThreadExecutionEvidence.wait_clocks
#print axioms ThreadExecutionEvidence.wait_events_clocks
end HopperMatmul.DescriptorBootstrap
