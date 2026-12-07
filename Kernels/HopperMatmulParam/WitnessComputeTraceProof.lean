import Kernels.HopperMatmulParam.WitnessRefillIterationProof
import Kernels.HopperMatmulParam.IterationProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Execute either answer to the actual source poll. Global legality of
that answer is deliberately not inferred from mere evaluator success. -/
theorem poll_choice_forward
    (p : Params) (profile : MachineProfile) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (counter : BitVec 32) (success : Bool) (s : MachineState) (index : Nat)
    (inputs : WaitInputs counter s) (reached : runState p profile initial thread O index=s)
    (pc : s.pc=32) (running : s.status=.running)
    (answer : O s.query=.scalar (.predicate success)) :
    runState p profile initial thread O (index+2)=pollResult p thread counter success s:=by
  have evaluated:=actual_wait p initial thread O counter success s inputs answer
  have waited:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O index
    s (waitResult p thread counter success s) (.mbarrier waitSpec) reached running
    (by rw [pc];exact wait_source) evaluated
  change runState p profile initial thread O (index+1)=_ at waited
  change MachineState.tick program (geometry p) thread profile (memory p initial) O
    (runState p profile initial thread O (index+1))=_
  rw [waited]
  have hs : (waitResult p thread counter success s).status=.running:=running
  have hp : (waitResult p thread counter success s).pc=33:=by change s.pc+1=33;omega
  simp only [MachineState.tick,hs,hp,wait_branch_source]
  exact actual_wait_branch p initial profile thread O counter success s running

/-- Every finite recorded source polling trace can be replayed forward.
This supplies execution evidence without assuming an already complete run. -/
theorem wait_trace_forward {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {s final : MachineState} {count : Nat}
    (profile : MachineProfile) (trace : WaitTrace p thread O counter s count final) :
    ∀ index,WaitInputs counter s → runState p profile initial thread O index=s →
      s.pc=32 → s.status=.running →
      runState p profile initial thread O (index+count)=final ∧ final.pc=34 ∧ final.status=.running:=by
  induction trace with
  | success s answer=>
    intro index inputs reached pc running
    have executed:=successful_poll_forward p profile initial thread O counter s index inputs reached pc running answer
    have frame:=poll_frame p thread counter true s
    exact ⟨executed,by simpa only [reduceIte,pc] using frame.1,frame.2.1.trans running⟩
  | retry s count final answer tail ih=>
    intro index inputs reached pc running
    have executed:=poll_choice_forward p profile initial thread O counter false s index inputs reached pc running answer
    have frame:=poll_frame p thread counter false s
    have nextPC : (pollResult p thread counter false s).pc=32:=by
      simpa only [Bool.false_eq_true,reduceIte] using frame.1
    obtain ⟨last,finalPC,finalRunning⟩:=ih (index+2)
      (poll_preserves_inputs p thread counter false s inputs) executed nextPC (frame.2.1.trans running)
    refine ⟨?_,finalPC,finalRunning⟩
    have same : index+(count+2)=(index+2)+count:=by omega
    simpa only [same] using last

/-- Actual operand/evaluation provenance plus the recorded finite poll trace
imply all ComputeRun intermediate states. This is shared by extracted and
constructed snapshots and requires no Complete premise. -/
theorem snapshot_compute_run {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (profile : MachineProfile) (snapshot : ComputeSnapshot p initial thread O counter entry)
    (index : Nat) (reached : runState p profile initial thread O index=entry)
    (pc : entry.pc=24) (running : entry.status=.running)
    (hc : entry.registers 6=some (.bits 32 counter)) :
    ComputeRun profile thread O index snapshot:=by
  have controlRun:=run_stage_control p initial profile thread O counter entry index pc running hc reached 8 (by decide)
  have controlFrame:=stage_frame counter entry 8 (by decide)
  obtain ⟨waitRun,waitPC,waitRunning⟩:=wait_trace_forward profile snapshot.trace (index+8)
    (stage_wait_inputs counter entry) controlRun (by rw [controlFrame.1,pc]) (controlFrame.2.1.trans running)
  have stageRegister : snapshot.waited.registers 8=some (.bits 32 (stageWord counter)):=
    (snapshot.trace.register_frame 8 (by decide)).trans (stage_registers counter entry).1
  have inputRun:=run_descriptor_control p initial profile thread O counter snapshot.waited (index+8+snapshot.polls)
    waitPC waitRunning stageRegister waitRun 5 (by decide)
  have inputFrame:=descriptor_frame counter snapshot.waited 5 (by decide)
  have inputPC : (descriptorPrefix counter snapshot.waited 5).pc=39:=by rw [inputFrame.1,waitPC]
  have inputRunning : (descriptorPrefix counter snapshot.waited 5).status=.running:=inputFrame.2.1.trans waitRunning
  have evaluated:=MachineState.evalWgmma_of_data (descriptorPrefix counter snapshot.waited 5) snapshot.issued
    (geometry p) thread (memory p initial) O multiplySpec snapshot.data snapshot.valid
  have issuedRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O
    (index+8+snapshot.polls+5) (descriptorPrefix counter snapshot.waited 5) snapshot.issued
    (.wgmma multiplySpec) inputRun inputRunning (by rw [inputPC];exact multiply_source) evaluated
  have dataFrame:=multiply_data_frame p thread (descriptorPrefix counter snapshot.waited 5) snapshot.data
  have issuedPC : snapshot.issued.pc=40:=by rw [snapshot.valid.nextState,dataFrame.1,inputPC]
  have issuedRunning : snapshot.issued.status=.running:=by
    rw [snapshot.valid.nextState,dataFrame.2.1];exact inputRunning
  have finalRun:=run_multiply_controls p initial profile thread O (index+8+snapshot.polls+5+1)
    snapshot.issued issuedRun issuedPC issuedRunning
  refine ⟨waitRun,inputRun,issuedRun,?_⟩
  simpa only [ComputeSnapshot.steps,ComputeSnapshot.final,computedState,Nat.add_assoc] using finalRun

#print axioms poll_choice_forward
#print axioms wait_trace_forward
#print axioms snapshot_compute_run
end HopperMatmulParam.Witness
