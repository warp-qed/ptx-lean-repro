import Kernels.HopperMatmulParam.StageAddressProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def waitSpec : MBarrierInstruction :=
  ⟨.sharedCTA,⟨.register 13,0⟩,.acquire,.cta,
    .wait .primary true (.register 7) 1 none true none⟩

structure WaitInputs (counter : BitVec 32) (s : MachineState) : Prop where
  phase : s.registers 7=some (.bits 32 (phaseWord counter))
  barrier : s.registers 13=some (.bits 32 (barrierWord counter))

def waitResult (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (s : MachineState) : MachineState :=
  {(({s with query:=s.query+1}).write 1 (.predicate success)).advance with
    events:=s.events++
      [⟨.program ⟨(geometry p).threadId thread,s.instruction,0,0⟩,
        .mbarrier ⟨objectAddress p thread (stageIndex counter),.acquire,.cta,
          .wait ⟨.primary,.parity (phaseWord counter),success,none⟩⟩⟩]}

theorem wait_source : program[32]?=some ⟨none,.mbarrier waitSpec⟩ := rfl
theorem wait_branch_source : program[33]?=some ⟨some ⟨1,true⟩,.scalar (.branch 32)⟩ := rfl

theorem stage_wait_inputs (counter : BitVec 32) (s : MachineState) :
    WaitInputs counter (stagePrefix counter s 8) :=
  ⟨(stage_registers counter s).2.1,(stage_registers counter s).2.2.2.2⟩

theorem wait_form : waitSpec.formValid := by
  simp [waitSpec,MBarrierInstruction.formValid]

theorem wait_address (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (s : MachineState) (inputs : WaitInputs counter s) :
    s.mbarrierAddress (geometry p) thread (memory p initial) waitSpec=
      .ok (objectAddress p thread (stageIndex counter)) := by
  apply actual_object_address p initial thread (stageIndex counter) s waitSpec rfl
  · simp [waitSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
      inputs.barrier,(stage_pointers counter).2.2,pure,Except.pure,bind,Except.bind]
  · simp [waitSpec,MBarrierInstruction.targetOwnerValid]

theorem actual_wait (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (counter : BitVec 32) (success : Bool) (s : MachineState) (inputs : WaitInputs counter s)
    (answer : O s.query=.scalar (.predicate success)) :
    s.evalMBarrier (geometry p) thread (memory p initial) O waitSpec=
      .ok (waitResult p thread counter success s) := by
  have address:=wait_address p initial thread counter s inputs
  have formBool:=decide_eq_true wait_form
  have token : waitSpec.tokenTargetValid ((geometry p).threadId thread)
      (objectAddress p thread (stageIndex counter)) := trivial
  have tokenBool:=decide_eq_true token
  simp only [MachineState.evalMBarrier,formBool,Bool.not_true,Bool.false_eq_true,reduceIte,
    bind,Except.bind,pure,Except.pure]
  rw [address]
  simp only [bind,Except.bind,pure,Except.pure,tokenBool,
    Bool.not_true,Bool.false_eq_true,reduceIte]
  dsimp only [waitSpec]
  simp only [MachineState.operand,inputs.phase,MachineState.bits,MachineState.readOracle,answer,
    bind,Except.bind,pure,Except.pure]
  rfl

#print axioms wait_source
#print axioms wait_branch_source
#print axioms stage_wait_inputs
#print axioms wait_form
#print axioms wait_address
#print axioms actual_wait
end HopperMatmulParam
