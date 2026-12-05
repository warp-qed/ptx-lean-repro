import Kernels.HopperMatmul.DescriptorBootstrapReadLoopProof
import Kernels.HopperMatmul.ComputeSuccessfulAcquireProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem ReadLoopEvidence.poll_counts {profile : MachineProfile} {initial : InitialMemory}
    {candidate : ExecutionCandidate (kernel params profile initial)} (loop : ReadLoopEvidence candidate) :
    loop.first.computed.polls=2 ∧ loop.second.computed.polls=2:=by
  have first:=loop.firstSteps
  have second:=loop.secondSteps
  change (8+loop.first.computed.polls+5+1+3)+refillTotalSteps 0 params.slices false+3=25 at first
  change (8+loop.second.computed.polls+5+1+3)+refillTotalSteps 1 params.slices false+3=25 at second
  have refill0 : refillTotalSteps 0 params.slices false=3:=by decide
  have refill1 : refillTotalSteps 1 params.slices false=3:=by decide
  rw [refill0] at first
  rw [refill1] at second
  omega

/-- These are actual dynamic instruction clocks derived from runState,
not event-list IDs or an assumed global scheduling order. -/
theorem ReadLoopEvidence.compute_clocks {profile : MachineProfile} {initial : InitialMemory}
    {candidate : ExecutionCandidate (kernel params profile initial)} (loop : ReadLoopEvidence candidate)
    (admitted : KernelAdmitted (kernel params profile initial)) :
    (descriptorPrefix 0 loop.first.computed.waited 5).instruction=31 ∧
      loop.first.computed.issued.instruction=32 ∧ loop.second.computed.waited.instruction=51:=by
  have firstControl:=loop.first.computed.input_control loop.entryPC
  have firstRunning : (descriptorPrefix 0 loop.first.computed.waited 5).status=.running:=
    firstControl.2.trans loop.entryRunning
  have firstClock:=MachineState.run_instruction_of_running program (geometry params) (coord params 8)
    profile (memory params) (candidate.oracle (coord params 8)) admitted.instructions
    (15+8+loop.first.computed.polls+5) (by
      change (runState params profile (coord params 8) (candidate.oracle (coord params 8)) (15+8+loop.first.computed.polls+5)).status=.running
      rw [loop.first.computeRun.inputRun]
      exact firstRunning)
  change (runState params profile (coord params 8) (candidate.oracle (coord params 8)) (15+8+loop.first.computed.polls+5)).instruction=15+8+loop.first.computed.polls+5+1 at firstClock
  rw [loop.first.computeRun.inputRun,loop.poll_counts.1] at firstClock
  have inputClock : (descriptorPrefix 0 loop.first.computed.waited 5).instruction=31:=firstClock
  have evaluation:=MachineState.evalWgmma_of_data (descriptorPrefix 0 loop.first.computed.waited 5)
    loop.first.computed.issued (geometry params) (coord params 8) (memory params)
    (candidate.oracle (coord params 8)) multiplySpec loop.first.computed.data loop.first.computed.valid
  have issuedClock:=MachineState.evalWgmma_instruction _ _ _ _ _ _ _ evaluation
  have stageFrame:=stage_frame 1 loop.first.final 8 (by decide)
  have waitControl:=loop.second.computed.trace.control (by rw [stageFrame.1,loop.firstPC])
  have waitedRunning : loop.second.computed.waited.status=.running:=
    waitControl.2.trans (stageFrame.2.1.trans loop.firstRunning)
  have waitedClock:=MachineState.run_instruction_of_running program (geometry params) (coord params 8)
    profile (memory params) (candidate.oracle (coord params 8)) admitted.instructions
    (40+8+loop.second.computed.polls) (by
      change (runState params profile (coord params 8) (candidate.oracle (coord params 8)) (40+8+loop.second.computed.polls)).status=.running
      rw [loop.second.computeRun.waitedRun]
      exact waitedRunning)
  change (runState params profile (coord params 8) (candidate.oracle (coord params 8)) (40+8+loop.second.computed.polls)).instruction=40+8+loop.second.computed.polls+1 at waitedClock
  rw [loop.second.computeRun.waitedRun,loop.poll_counts.2] at waitedClock
  exact ⟨inputClock,by rw [issuedClock,inputClock],waitedClock⟩

/-- The second real successful acquire occurs at clock49 on stage1.
The event and physical protocol remain the original ones. -/
theorem ReadLoopEvidence.second_wait_in_graph {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} (w : ConsistencyWitness)
    (loop : ReadLoopEvidence e.execution) (admitted : KernelAdmitted (kernel params profile initial)) :
    ∃ wait,(w.graph e).event? wait=some (successfulAcquireEvent params (coord params 8) 1 49) ∧
      (w.graph e).mbarrier? wait=some (successfulAcquireRecord params (coord params 8) 1):=by
  obtain ⟨before,answer,clock,member⟩:=loop.second.computed.trace.successful_acquire
  have waitedClock:=loop.compute_clocks admitted |>.2.2
  have beforeClock : before.instruction=49:=by omega
  rw [beforeClock] at member
  have stageFrame:=stage_frame 1 loop.first.final 8 (by decide)
  have waitControl:=loop.second.computed.trace.control (by rw [stageFrame.1,loop.firstPC])
  have waitedRunning : loop.second.computed.waited.status=.running:=
    waitControl.2.trans (stageFrame.2.1.trans loop.firstRunning)
  have beforeExit:=MachineState.running_index_before_exit program (geometry params) (coord params 8) profile
    (memory params) (e.execution.oracle (coord params 8)) (e.execution.steps (coord params 8))
    (40+8+loop.second.computed.polls) (loop.complete (coord params 8)) (by
      change (runState params profile (coord params 8) (e.execution.oracle (coord params 8)) (40+8+loop.second.computed.polls)).status=.running
      rw [loop.second.computeRun.waitedRun]
      exact waitedRunning)
  obtain ⟨wait,here⟩:=observed_event_of_prefix e admitted (coord params 8)
    (40+8+loop.second.computed.polls) (by omega) loop.second.computed.waited loop.second.computeRun.waitedRun
    (successfulAcquireEvent params (coord params 8) 1 49) member
  have actual : (w.graph e).event? wait=some (successfulAcquireEvent params (coord params 8) 1 49):=
    here w.rf w.co w.sc
  refine ⟨wait,actual,?_⟩
  simp only [ExecutionGraph.mbarrier?,actual,successfulAcquireEvent]

#print axioms ReadLoopEvidence.poll_counts
#print axioms ReadLoopEvidence.compute_clocks
#print axioms ReadLoopEvidence.second_wait_in_graph
end HopperMatmul.DescriptorBootstrap
