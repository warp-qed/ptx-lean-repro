import Kernels.HopperMatmulParam.WaitInstructionProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem wait_answer_required (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (counter : BitVec 32) (s next : MachineState) (inputs : WaitInputs counter s)
    (evaluation : s.evalMBarrier (geometry p) thread (memory p initial) O waitSpec=.ok next) :
    ∃ success,O s.query=.scalar (.predicate success) := by
  have address:=wait_address p initial thread counter s inputs
  have formBool:=decide_eq_true wait_form
  have token : waitSpec.tokenTargetValid ((geometry p).threadId thread)
      (objectAddress p thread (stageIndex counter)) := trivial
  have tokenBool:=decide_eq_true token
  simp only [MachineState.evalMBarrier,formBool,Bool.not_true,Bool.false_eq_true,reduceIte,
    bind,Except.bind,pure,Except.pure] at evaluation
  rw [address] at evaluation
  simp only [bind,Except.bind,pure,Except.pure,tokenBool,
    Bool.not_true,Bool.false_eq_true,reduceIte] at evaluation
  dsimp only [waitSpec] at evaluation
  simp only [MachineState.operand,inputs.phase,MachineState.bits,
    bind,Except.bind,pure,Except.pure] at evaluation
  cases answer : O s.query with
  | scalar value=>
    cases value with
    | predicate success=>exact ⟨success,rfl⟩
    | bits width value=>
      simp [MachineState.readOracle,answer,bind,Except.bind,pure,Except.pure] at evaluation
    | real format value=>
      simp [MachineState.readOracle,answer,bind,Except.bind,pure,Except.pure] at evaluation
    | packedReal format lanes values=>
      simp [MachineState.readOracle,answer,bind,Except.bind,pure,Except.pure] at evaluation
  | tensorMap2D map=>
    simp [MachineState.readOracle,answer,bind,Except.bind,pure,Except.pure] at evaluation
  | bytes size payload=>
    simp [MachineState.readOracle,answer,bind,Except.bind,pure,Except.pure] at evaluation
  | permutation size order=>
    simp [MachineState.readOracle,answer,bind,Except.bind,pure,Except.pure] at evaluation

theorem successful_wait (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (counter : BitVec 32) (s next : MachineState) (inputs : WaitInputs counter s)
    (evaluation : s.evalMBarrier (geometry p) thread (memory p initial) O waitSpec=.ok next) :
    ∃ success,O s.query=.scalar (.predicate success) ∧
      next=waitResult p thread counter success s := by
  obtain ⟨success,answer⟩:=wait_answer_required p initial thread O counter s next inputs evaluation
  exact ⟨success,answer,Except.ok.inj
    (evaluation.symm.trans (actual_wait p initial thread O counter success s inputs answer))⟩

theorem wait_frame (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (s : MachineState) :
    (waitResult p thread counter success s).pc=s.pc+1 ∧
    (waitResult p thread counter success s).status=s.status ∧
    (waitResult p thread counter success s).query=s.query+1 ∧
    (waitResult p thread counter success s).instruction=s.instruction+1 := by
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem wait_preserves_inputs (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (s : MachineState) (inputs : WaitInputs counter s) :
    WaitInputs counter (waitResult p thread counter success s) := by
  constructor <;>
    simp [waitResult,MachineState.write,MachineState.advance,PTX.put,inputs.phase,inputs.barrier]

theorem wait_preserves_counter (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (s : MachineState) :
    (waitResult p thread counter success s).registers 6=s.registers 6 := by
  simp [waitResult,MachineState.write,MachineState.advance,PTX.put]

theorem wait_preserves_accumulators (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (s : MachineState) (element : Fin 4) :
    (waitResult p thread counter success s).registers (30+element.val)=s.registers (30+element.val) := by
  fin_cases element <;>simp [waitResult,MachineState.write,MachineState.advance,PTX.put]

#print axioms wait_answer_required
#print axioms successful_wait
#print axioms wait_frame
#print axioms wait_preserves_inputs
#print axioms wait_preserves_counter
#print axioms wait_preserves_accumulators
end HopperMatmulParam
