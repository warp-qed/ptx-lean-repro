import Kernels.HopperMatmulParam.WaitProvenanceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def pollResult (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (s : MachineState) : MachineState :=
  if success then (waitResult p thread counter success s).advance
  else {(waitResult p thread counter success s).advance with pc:=32}

theorem actual_wait_branch (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (counter : BitVec 32)
    (success : Bool) (s : MachineState) (running : s.status=.running) :
    (waitResult p thread counter success s).step (geometry p) thread profile (memory p initial) O
      ⟨some ⟨1,true⟩,.scalar (.branch 32)⟩=pollResult p thread counter success s := by
  cases success <;>
    simp [pollResult,waitResult,MachineState.step,MachineState.predicate,
      MachineState.evalOpcode,MachineState.evalScalar,MachineState.write,
      MachineState.advance,PTX.put,running,pure,Except.pure]

theorem poll_frame (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (s : MachineState) :
    (pollResult p thread counter success s).pc=(if success then s.pc+2 else 32) ∧
    (pollResult p thread counter success s).status=s.status ∧
    (pollResult p thread counter success s).query=s.query+1 ∧
    (pollResult p thread counter success s).instruction=s.instruction+2 := by
  cases success <;>
    simp [pollResult,waitResult,MachineState.write,MachineState.advance]

theorem poll_preserves_inputs (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (s : MachineState) (inputs : WaitInputs counter s) :
    WaitInputs counter (pollResult p thread counter success s) := by
  constructor <;> cases success <;>
    simp [pollResult,waitResult,MachineState.advance,MachineState.write,PTX.put,
      inputs.phase,inputs.barrier]

theorem complete_poll_step (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (counter : BitVec 32) (s : MachineState) (inputs : WaitInputs counter s)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=32) (running : s.status=.running) :
    ∃ success,O s.query=.scalar (.predicate success) ∧
      runState p profile initial thread O (index+2)=pollResult p thread counter success s := by
  have hr : (runState p profile initial thread O index).status=.running := by rw [reached];exact running
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p initial)
    O steps index complete hr
  obtain ⟨wait,evaluation,runWait⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p initial) O steps index (.mbarrier waitSpec)
    complete before hr (by
      change program[(runState p profile initial thread O index).pc]?=_
      rw [reached,pc];exact wait_source)
  change (runState p profile initial thread O index).evalMBarrier (geometry p) thread (memory p initial) O waitSpec=
    .ok wait at evaluation
  rw [reached] at evaluation
  obtain ⟨success,answer,hw⟩:=successful_wait p initial thread O counter s wait inputs evaluation
  rw [hw] at runWait
  change runState p profile initial thread O (index+1)=_ at runWait
  refine ⟨success,answer,?_⟩
  change MachineState.tick program (geometry p) thread profile (memory p initial) O
    (runState p profile initial thread O (index+1))=_
  rw [runWait]
  have hs : (waitResult p thread counter success s).status=.running:=running
  have hp : (waitResult p thread counter success s).pc=33 := by
    change s.pc+1=33
    omega
  simp only [MachineState.tick,hs,hp,wait_branch_source]
  exact actual_wait_branch p initial profile thread O counter success s running

#print axioms actual_wait_branch
#print axioms poll_frame
#print axioms poll_preserves_inputs
#print axioms complete_poll_step
end HopperMatmulParam
