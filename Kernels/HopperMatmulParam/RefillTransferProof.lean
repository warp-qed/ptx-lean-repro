import Kernels.HopperMatmulParam.RefillDispatchProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def refillExpectSpec : MBarrierInstruction :=
  ⟨.sharedCTA,⟨.register 13,0⟩,.release,.cta,
    .arrive (.immediate (.bits 32 1)) false (some (.immediate (.bits 32 2304))) false none⟩

def refillTmaSpec (role : Fin 2) : Tma2DInstruction :=
  ⟨⟨.register (20+role.val),0⟩,.register 10,.immediate (.bits 32 0),
    ⟨.register (11+role.val),0⟩,.sharedCTA,⟨.register 13,0⟩,.sharedCTA,none⟩

theorem refill_expect_source : program[48]?=some ⟨none,.mbarrier refillExpectSpec⟩ := rfl
theorem refill_tma_source (role : Fin 2) :
    program[49+role.val]?=some ⟨none,.tma2D (refillTmaSpec role)⟩ := by
  fin_cases role <;> rfl

theorem refill_expect_address (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (s : MachineState)
    (hb : s.registers 13=some (.bits 32 (barrierWord counter))) :
    s.mbarrierAddress (geometry p) thread (memory p initial) refillExpectSpec=
      .ok (objectAddress p thread (stageIndex counter)) := by
  apply actual_object_address p initial thread (stageIndex counter) s refillExpectSpec rfl
  · simp [refillExpectSpec,MachineState.memoryPointer,MachineState.operand,
      MachineState.pointerBits,hb,(stage_pointers counter).2.2,
      pure,Except.pure,bind,Except.bind]
  · simp [refillExpectSpec,MBarrierInstruction.targetOwnerValid]

theorem actual_refill_expect (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p)) (O : Oracle)
    (counter : BitVec 32) (s : MachineState)
    (hb : s.registers 13=some (.bits 32 (barrierWord counter))) :
    s.evalMBarrier (geometry p) thread (memory p initial) O refillExpectSpec=
      .ok (expectResult p thread (stageIndex counter) s) := by
  have address:=refill_expect_address p initial thread counter s hb
  have form : refillExpectSpec.formValid := by simp [refillExpectSpec,MBarrierInstruction.formValid]
  have formBool:=decide_eq_true form
  have token : refillExpectSpec.tokenTargetValid ((geometry p).threadId thread)
      (objectAddress p thread (stageIndex counter)) := Or.inl rfl
  have tokenBool:=decide_eq_true token
  simp only [MachineState.evalMBarrier,formBool,Bool.not_true,Bool.false_eq_true,reduceIte,
    bind,Except.bind,pure,Except.pure]
  rw [address]
  simp only [bind,Except.bind,pure,Except.pure,tokenBool,
    Bool.not_true,Bool.false_eq_true,reduceIte]
  dsimp only [refillExpectSpec,MachineState.uint32Operand,MachineState.operand,MachineState.bits,
    bind,Except.bind,pure,Except.pure]
  rfl

theorem complete_refill_tma (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (role : Fin 2) (s : MachineState)
    (reached : runState p profile initial thread O index=s)
    (pc : s.pc=49+role.val) (running : s.status=.running) :
    ∃ next,runState p profile initial thread O (index+1)=next ∧
      TmaTransfer p initial thread O (refillTmaSpec role) s next := by
  have hr : (runState p profile initial thread O index).status=.running := by rw [reached];exact running
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile (memory p initial)
    O steps index complete hr
  obtain ⟨next,evaluation,runNext⟩:=MachineState.run_unconditional_opcode_success_of_exit
    program (geometry p) thread profile (memory p initial) O steps index (.tma2D (refillTmaSpec role))
    complete before hr (by
      change program[(runState p profile initial thread O index).pc]?=_
      rw [reached,pc];exact refill_tma_source role)
  change (runState p profile initial thread O index).evalTma2D (geometry p) thread (memory p initial) O
    (refillTmaSpec role)=.ok next at evaluation
  rw [reached] at evaluation
  exact ⟨next,runNext,tma_transfer_of_eval p initial thread O _ s next evaluation⟩

/-- The selected barrier's actual 2304-byte expectation is followed by both
actual refill transfers. Actual fixed/ordinary descriptor inputs and Oracle data payloads remain in the provenance. -/
theorem complete_refill_pair (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (counter : BitVec 32) (s : MachineState)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=48) (running : s.status=.running)
    (hb : s.registers 13=some (.bits 32 (barrierWord counter))) :
    ∃ first second final,
      first=expectResult p thread (stageIndex counter) s ∧
      runState p profile initial thread O (index+1)=first ∧
      runState p profile initial thread O (index+2)=second ∧
      runState p profile initial thread O (index+3)=final ∧
      TmaTransfer p initial thread O (refillTmaSpec 0) first second ∧
      TmaTransfer p initial thread O (refillTmaSpec 1) second final ∧
      final.pc=51 ∧ final.status=.running ∧ final.registers=s.registers ∧
      final.instruction=s.instruction+3 := by
  let first:=expectResult p thread (stageIndex counter) s
  have firstRun:=MachineState.run_step_of_eval program (geometry p) thread profile (memory p initial) O index
    s first (.mbarrier refillExpectSpec) reached running (by rw [pc];exact refill_expect_source)
    (actual_refill_expect p initial thread O counter s hb)
  have firstPC : first.pc=49 := by change s.pc+1=49;omega
  have firstRunning : first.status=.running := running
  obtain ⟨second,secondRun,dataA⟩:=complete_refill_tma p initial profile thread O steps (index+1)
    complete 0 first firstRun firstPC firstRunning
  change runState p profile initial thread O (index+2)=second at secondRun
  have secondPC : second.pc=50 := by rw [dataA.pc,firstPC]
  have secondRunning : second.status=.running := dataA.status.trans firstRunning
  obtain ⟨final,finalRun,dataB⟩:=complete_refill_tma p initial profile thread O steps (index+2)
    complete 1 second secondRun secondPC secondRunning
  change runState p profile initial thread O (index+3)=final at finalRun
  refine ⟨first,second,final,rfl,firstRun,secondRun,finalRun,dataA,dataB,?_,?_,?_,?_⟩
  · rw [dataB.pc,secondPC]
  · exact dataB.status.trans secondRunning
  · exact dataB.registers.trans dataA.registers
  · rw [dataB.instruction,dataA.instruction]
    rfl

#print axioms refill_expect_source
#print axioms refill_tma_source
#print axioms refill_expect_address
#print axioms actual_refill_expect
#print axioms complete_refill_tma
#print axioms complete_refill_pair
end HopperMatmulParam
