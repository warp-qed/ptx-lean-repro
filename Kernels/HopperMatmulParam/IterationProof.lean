import Kernels.HopperMatmulParam.IterationFramesProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

structure ComputeRun {p : Params} {initial : InitialMemory} (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (index : Nat) {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) : Prop where
  waitedRun : runState p profile initial thread O (index+8+snapshot.polls)=snapshot.waited
  inputRun : runState p profile initial thread O (index+8+snapshot.polls+5)=descriptorPrefix counter snapshot.waited 5
  issuedRun : runState p profile initial thread O (index+8+snapshot.polls+5+1)=snapshot.issued
  finalRun : runState p profile initial thread O (index+snapshot.steps)=snapshot.final

structure IterationSnapshot (p : Params) (initial : InitialMemory) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (index : Nat) (counter tripCount : BitVec 32) (producer : Bool) (entry : MachineState) where
  computed : ComputeSnapshot p initial thread O counter entry
  computeRun : ComputeRun profile thread O index computed
  refilled : MachineState
  refillData : RefillData p initial thread O counter tripCount producer computed.final refilled
  refillRun : runState p profile initial thread O
    (index+computed.steps+refillTotalSteps counter tripCount producer)=refilled
  refillPC : refilled.pc=51
  refillRunning : refilled.status=.running
  refillRegisters : refilled.registers=(refillDispatch counter tripCount producer computed.final).registers

def IterationSnapshot.final {p : Params} {initial : InitialMemory} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {index : Nat} {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) : MachineState :=
  loopBackedge counter tripCount snapshot.refilled

def IterationSnapshot.steps {p : Params} {initial : InitialMemory} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {index : Nat} {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) : Nat :=
  snapshot.computed.steps+refillTotalSteps counter tripCount producer+3

theorem iteration_steps_positive {p : Params} {initial : InitialMemory} {profile : MachineProfile} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {index : Nat} {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry) :
    0<snapshot.steps := by
  unfold IterationSnapshot.steps
  omega

/-- One whole actual source iteration. All asynchronous data/protocol
evidence stays attached; the snapshot does not replace Consistent. -/
theorem complete_iteration (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (counter tripCount : BitVec 32) (producer : Bool) (s : MachineState)
    (inputs : LoopInputs counter tripCount producer s)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=24) (running : s.status=.running) :
    ∃ snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer s,
      runState p profile initial thread O (index+snapshot.steps)=snapshot.final ∧
      snapshot.final.pc=(if loopFlag counter tripCount then 24 else 54) ∧
      snapshot.final.status=.running ∧
      LoopInputs (nextCounter counter) tripCount producer snapshot.final ∧
      ∀ slot,snapshot.final.registers (stableRegister slot)=s.registers (stableRegister slot) := by
  obtain ⟨computed,waitRun,inputRun,issuedRun,computeRun,computePC,computeRunning,held⟩:=
    complete_compute p initial profile thread O steps index complete counter s reached pc running inputs.counterValue
  obtain ⟨computeInputs,barrier,computeStable⟩:=compute_loop_inputs computed inputs held
  obtain ⟨refilled,refillRun,data,refillPC,refillRunning,registers,instruction⟩:=
    complete_refill_iteration p initial profile thread O steps (index+computed.steps) complete counter tripCount
      producer computed.final computeInputs.counterValue computeInputs.tripValue computeInputs.producerValue
      barrier computeRun computePC computeRunning
  obtain ⟨refillInputs,refillStable⟩:=refill_loop_inputs counter tripCount producer computed.final refilled
    computeInputs registers
  have backRun:=run_loop_backedge p initial profile thread O counter tripCount refilled
    (index+computed.steps+refillTotalSteps counter tripCount producer)
    refillInputs.counterValue refillInputs.tripValue refillRun refillPC refillRunning
  have frame:=loop_backedge_frame counter tripCount refilled refillPC
  obtain ⟨backInputs,backStable⟩:=backedge_loop_inputs counter tripCount producer refilled refillInputs
  let snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer s :=
    ⟨computed,⟨waitRun,inputRun,issuedRun,computeRun⟩,refilled,data,refillRun,refillPC,refillRunning,registers⟩
  refine ⟨snapshot,?_,frame.1,frame.2.1.trans refillRunning,backInputs,?_⟩
  · simpa only [IterationSnapshot.steps,IterationSnapshot.final,snapshot,Nat.add_assoc] using backRun
  · intro slot
    exact (backStable slot).trans ((refillStable slot).trans (computeStable slot))

#print axioms iteration_steps_positive
#print axioms complete_iteration
end HopperMatmulParam
