import Kernels.HopperMatmulParam.WitnessLoopObjectProof
import Kernels.HopperMatmulParam.SourceCtaClockProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- The real successful wait's instruction clock is tied to its actual
interpreter index. It is not chosen by a matching or a global scheduler. -/
theorem selected_iteration_wait_clock
    {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (single : snapshot.computed.steps=19) (admission : checkFoundationProgram program=.ok ()) :
    (stagePrefix counter entry 8).instruction=index+9 := by
  have polls : snapshot.computed.polls=2 := by unfold ComputeSnapshot.steps at single;omega
  have computedRunning : snapshot.computed.final.status=.running :=
    snapshot.refillData.source_status.symm.trans snapshot.refillRunning
  have control:=(multiply_controls_frame p thread snapshot.computed.issued).2.1
  have issuedRunning : snapshot.computed.issued.status=.running:=control.symm.trans computedRunning
  have issuedClock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p initial) O
    admission (index+8+snapshot.computed.polls+5+1) (by
      change (runState p profile initial thread O _).status=.running
      rw [snapshot.computeRun.issuedRun]
      exact issuedRunning)
  change (runState p profile initial thread O _).instruction=_ at issuedClock
  rw [snapshot.computeRun.issuedRun] at issuedClock
  have dataClock : snapshot.computed.issued.instruction=
      (descriptorPrefix counter snapshot.computed.waited 5).instruction+1 := by
    rw [snapshot.computed.valid.nextState]
    unfold MachineState.WgmmaData.next
    dsimp only [MachineState.advance]
    rw [MachineState.writeRegisters_instruction]
  have inputClock:=(descriptor_frame counter snapshot.computed.waited 5 (by decide)).2.2.2.1
  have waited:=(wait_trace_single_success snapshot.computed.trace polls).1
  have pollClock : snapshot.computed.waited.instruction=(stagePrefix counter entry 8).instruction+2 := by
    rw [waited]
    rfl
  rw [dataClock,inputClock,pollClock,polls] at issuedClock
  omega

#print axioms selected_iteration_wait_clock
end HopperMatmulParam.Witness
