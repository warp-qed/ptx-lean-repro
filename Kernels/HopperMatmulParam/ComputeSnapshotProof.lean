import Kernels.HopperMatmulParam.RefillIterationProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

def heldRegister (slot : Fin 8) : Register :=
  [0,4,5,6,13,20,21,22][slot.val]'(by exact slot.isLt)

def computedState (p : Params) (thread : ThreadCoord (geometry p)) (issued : MachineState) : MachineState :=
  afterMultiplyBarrier p thread (afterWaitGroup p thread (afterCommit p thread issued))

/-- Complete operand snapshots from actual computation, for later global
synchronization/data arguments. No numerical product equality is assumed. -/
structure ComputeSnapshot (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (O : Oracle) (counter : BitVec 32) (entry : MachineState) where
  polls : Nat
  waited : MachineState
  issued : MachineState
  data : MachineState.WgmmaData multiplySpec
  trace : WaitTrace p thread O counter (stagePrefix counter entry 8) polls waited
  valid : data.Valid (descriptorPrefix counter waited 5) issued (geometry p) thread (memory p initial) O

def ComputeSnapshot.final {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) : MachineState :=
  computedState p thread snapshot.issued

def ComputeSnapshot.steps {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) : Nat := 8+snapshot.polls+5+1+3

theorem complete_compute (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (counter : BitVec 32) (s : MachineState)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=24) (running : s.status=.running)
    (hc : s.registers 6=some (.bits 32 counter)) :
    ∃ snapshot : ComputeSnapshot p initial thread O counter s,
      runState p profile initial thread O (index+8+snapshot.polls)=snapshot.waited ∧
      runState p profile initial thread O (index+8+snapshot.polls+5)=descriptorPrefix counter snapshot.waited 5 ∧
      runState p profile initial thread O (index+8+snapshot.polls+5+1)=snapshot.issued ∧
      runState p profile initial thread O (index+snapshot.steps)=snapshot.final ∧
      snapshot.final.pc=43 ∧ snapshot.final.status=.running ∧
      (∀ slot,snapshot.final.registers (heldRegister slot)=
        (stagePrefix counter s 8).registers (heldRegister slot)) := by
  have controlRun:=run_stage_control p initial profile thread O counter s index pc running hc reached 8 (by decide)
  have controlFrame:=stage_frame counter s 8 (by decide)
  obtain ⟨polls,waited,waitRun,trace,waitPC,waitRunning⟩:=
    complete_wait_loop p initial profile thread O steps (index+8) complete counter (stagePrefix counter s 8)
      (stage_wait_inputs counter s) controlRun (by rw [controlFrame.1,pc]) (controlFrame.2.1.trans running)
  have waitedStage : waited.registers 8=some (.bits 32 (stageWord counter)) :=
    (trace.register_frame 8 (by decide)).trans (stage_registers counter s).1
  let input:=descriptorPrefix counter waited 5
  have inputRun:=run_descriptor_control p initial profile thread O counter waited (index+8+polls)
    waitPC waitRunning waitedStage waitRun 5 (by decide)
  have inputFrame:=descriptor_frame counter waited 5 (by decide)
  have inputPC : input.pc=39 := by rw [inputFrame.1,waitPC]
  have inputRunning : input.status=.running := inputFrame.2.1.trans waitRunning
  obtain ⟨issued,data,issuedRun,evaluation,valid⟩:=
    complete_multiply_issue p initial profile thread O steps (index+8+polls+5) complete input inputRun
      inputPC inputRunning
  have dataFrame:=multiply_data_frame p thread input data
  have issuedPC : issued.pc=40 := by rw [valid.nextState,dataFrame.1,inputPC]
  have issuedRunning : issued.status=.running := by
    rw [valid.nextState,dataFrame.2.1];exact inputRunning
  have controlsRun:=run_multiply_controls p initial profile thread O (index+8+polls+5+1)
    issued issuedRun issuedPC issuedRunning
  have controlsFrame:=multiply_controls_frame p thread issued
  let snapshot : ComputeSnapshot p initial thread O counter s:=⟨polls,waited,issued,data,trace,valid⟩
  refine ⟨snapshot,waitRun,inputRun,issuedRun,?_,?_,?_,?_⟩
  · simpa only [ComputeSnapshot.steps,ComputeSnapshot.final,snapshot,computedState,Nat.add_assoc] using controlsRun
  · exact controlsFrame.1.trans (by rw [issuedPC])
  · exact controlsFrame.2.1.trans issuedRunning
  · intro slot
    have lt : heldRegister slot<30 := by fin_cases slot <;> decide
    have n1 : heldRegister slot≠1 := by fin_cases slot <;> decide
    have n23 : heldRegister slot≠23 := by fin_cases slot <;> decide
    have n24 : heldRegister slot≠24 := by fin_cases slot <;> decide
    have n25 : heldRegister slot≠25 := by fin_cases slot <;> decide
    have matrixFrame : issued.registers (heldRegister slot)=input.registers (heldRegister slot) := by
      rw [valid.nextState]
      exact dataFrame.2.2 ⟨heldRegister slot,lt⟩
    change (computedState p thread issued).registers _=_
    change issued.registers (heldRegister slot)=_
    exact matrixFrame.trans ((descriptor_register_frame counter waited (heldRegister slot) n23 n24 n25).trans
      (trace.register_frame (heldRegister slot) n1))

#print axioms complete_compute
end HopperMatmulParam
