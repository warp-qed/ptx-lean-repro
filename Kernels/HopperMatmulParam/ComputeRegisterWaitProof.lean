import Kernels.HopperMatmulParam.FixedWitnessGroupProof
import Common.Proof.Execution.State.RegisterUseProvenance
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem compute_commit_metadata_empty (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ExecutionCandidate (kernel p profile initial)) (admitted : KernelAdmitted (kernel p profile initial))
    (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.oracle thread) start snapshot)
    (pc : entry.pc=24) (running : entry.status=.running)
    (index : Nat) (use : InstructionRegisterUse) (found : e.registerUseAt thread index=some use)
    (lower : (descriptorPrefix counter snapshot.waited 5).instruction<use.dynamicInstruction)
    (upper : use.dynamicInstruction<(descriptorPrefix counter snapshot.waited 5).instruction+2) :
    use.ordinaryFootprint.reads=[] ∧ use.ordinaryFootprint.writes=[] := by
  let input:=descriptorPrefix counter snapshot.waited 5
  let inputIndex:=start+8+snapshot.polls+5
  obtain ⟨inputPC,inputStatus⟩:=snapshot.input_control pc
  have inputClock:=MachineState.run_instruction_of_running program (geometry p) thread profile (memory p initial)
    (e.oracle thread) admitted.instructions inputIndex (by
      change (runState p profile initial thread (e.oracle thread) inputIndex).status=.running
      rw [run.inputRun];exact inputStatus.trans running)
  change (runState p profile initial thread (e.oracle thread) inputIndex).instruction=inputIndex+1 at inputClock
  rw [run.inputRun] at inputClock
  have useClock:=e.registerUseAt_instruction admitted.instructions thread index use found
  have indexEq : index=inputIndex+1 := by omega
  obtain ⟨before,active,instruction,fetch,usePC,footprint⟩:=e.registerUseAt_source thread index use found
  have issuedRun : MachineState.run (kernel p profile initial).program (kernel p profile initial).geometry
      thread (kernel p profile initial).profile (kernel p profile initial).memory (e.oracle thread)
      (inputIndex+1)=snapshot.issued := run.issuedRun
  rw [indexEq,issuedRun] at fetch footprint
  have dataFrame:=multiply_data_frame p thread input snapshot.data
  have issuedPC : snapshot.issued.pc=40 := by
    rw [snapshot.valid.nextState,dataFrame.1,inputPC]
  change program[snapshot.issued.pc]?=some instruction at fetch
  rw [issuedPC,multiply_commit_source] at fetch
  have instructionEq : instruction=⟨none,.asyncCommit .wgmma⟩ := (Option.some.inj fetch).symm
  rw [instructionEq] at footprint
  rw [footprint]
  exact ⟨rfl,rfl⟩

/-- Ordinary accumulator accesses cannot occur strictly after issue and
before the actual wait-group instruction two dynamic instructions later. -/
theorem compute_no_early_accumulator_touch (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ExecutionCandidate (kernel p profile initial)) (admitted : KernelAdmitted (kernel p profile initial))
    (thread : ThreadCoord (geometry p)) (start : Nat) (counter : BitVec 32) (entry : MachineState)
    (snapshot : ComputeSnapshot p initial thread (e.oracle thread) counter entry)
    (run : ComputeRun profile thread (e.oracle thread) start snapshot)
    (pc : entry.pc=24) (running : entry.status=.running) (element : Fin 4) :
    e.noOrdinaryRegisterTouch ((geometry p).threadId thread)
      (descriptorPrefix counter snapshot.waited 5).instruction
      ((descriptorPrefix counter snapshot.waited 5).instruction+2) (30+element.val) := by
  intro dynamic lower upper
  rintro ⟨coord,sameThread,touch⟩
  have coordEq : coord=thread := (geometry p).threadId_injective sameThread
  subst coord
  rcases touch with read | write
  · obtain ⟨index,use,found,clock,member⟩:=read
    have empty:=compute_commit_metadata_empty p profile initial e admitted thread start counter entry
      snapshot run pc running index use found (by rw [clock];exact lower) (by rw [clock];exact upper)
    rw [empty.1] at member
    exact List.not_mem_nil member
  · obtain ⟨index,use,found,clock,member⟩:=write
    have empty:=compute_commit_metadata_empty p profile initial e admitted thread start counter entry
      snapshot run pc running index use found (by rw [clock];exact lower) (by rw [clock];exact upper)
    rw [empty.2] at member
    exact List.not_mem_nil member

#print axioms compute_commit_metadata_empty
#print axioms compute_no_early_accumulator_touch
end HopperMatmulParam
