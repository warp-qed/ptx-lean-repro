import Kernels.HopperMatmulParam.IterationProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A trace of complete actual source iterations, including all computation
and optional refill snapshots. It is not a new execution semantics. -/
inductive LoopTrace (p : Params) (initial : InitialMemory) (profile : MachineProfile) (thread : ThreadCoord (geometry p))
    (O : Oracle) (tripCount : BitVec 32) (producer : Bool) :
    Nat → BitVec 32 → MachineState → Nat → MachineState → Prop where
  | finish {index counter entry}
      (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
      (exit : loopFlag counter tripCount=false) :
      LoopTrace p initial profile thread O tripCount producer index counter entry snapshot.steps snapshot.final
  | advance {index counter entry}
      (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
      (again : loopFlag counter tripCount=true) {count final}
      (tail : LoopTrace p initial profile thread O tripCount producer
        (index+snapshot.steps) (nextCounter counter) snapshot.final count final) :
      LoopTrace p initial profile thread O tripCount producer index counter entry (count+snapshot.steps) final

private theorem complete_loop_aux (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (tripCount : BitVec 32) (producer : Bool) (budget : Nat) :
    ∀ index counter s,steps-index<budget → LoopInputs counter tripCount producer s →
      runState p profile initial thread O index=s → s.pc=24 → s.status=.running →
      ∃ count final,runState p profile initial thread O (index+count)=final ∧
        LoopTrace p initial profile thread O tripCount producer index counter s count final ∧
        final.pc=54 ∧ final.status=.running ∧
        ∀ slot,final.registers (stableRegister slot)=s.registers (stableRegister slot) := by
  induction budget with
  | zero=>
    intro index counter s bound inputs reached pc running
    omega
  | succ budget ih=>
    intro index counter s bound inputs reached pc running
    obtain ⟨snapshot,runNext,nextPC,nextRunning,nextInputs,stable⟩:=
      complete_iteration p initial profile thread O steps index complete counter tripCount producer s
        inputs reached pc running
    cases flag : loopFlag counter tripCount
    · refine ⟨snapshot.steps,snapshot.final,runNext,.finish snapshot flag,?_,nextRunning,stable⟩
      simpa only [flag,Bool.false_eq_true,reduceIte] using nextPC
    · have continuedPC : snapshot.final.pc=24 := by
        simpa only [flag,reduceIte] using nextPC
      have futureRunning : (runState p profile initial thread O (index+snapshot.steps)).status=.running := by
        rw [runNext];exact nextRunning
      have futureBefore:=MachineState.running_index_before_exit program (geometry p) thread profile
        (memory p initial) O steps (index+snapshot.steps) complete futureRunning
      have positive:=iteration_steps_positive snapshot
      have remaining : steps-index=(steps-(index+snapshot.steps))+snapshot.steps := by omega
      have less : steps-(index+snapshot.steps)<budget := by omega
      obtain ⟨count,final,tailRun,tailTrace,finalPC,finalRunning,finalStable⟩:=
        ih (index+snapshot.steps) (nextCounter counter) snapshot.final less nextInputs
          runNext continuedPC nextRunning
      refine ⟨count+snapshot.steps,final,?_,.advance snapshot flag tailTrace,finalPC,finalRunning,?_⟩
      · have addIndex : index+(count+snapshot.steps)=(index+snapshot.steps)+count := by omega
        rw [addIndex];exact tailRun
      · intro slot
        exact (finalStable slot).trans (stable slot)

/-- Any actual Complete run at the loop head reaches the output segment
after a finite trace of whole iterations. This does not prove termination. -/
theorem complete_loop (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (counter tripCount : BitVec 32) (producer : Bool) (s : MachineState)
    (inputs : LoopInputs counter tripCount producer s)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=24) (running : s.status=.running) :
    ∃ count final,runState p profile initial thread O (index+count)=final ∧
      LoopTrace p initial profile thread O tripCount producer index counter s count final ∧
      final.pc=54 ∧ final.status=.running ∧
      ∀ slot,final.registers (stableRegister slot)=s.registers (stableRegister slot) :=
  complete_loop_aux p initial profile thread O steps complete tripCount producer (steps-index+1)
    index counter s (Nat.lt_succ_self _) inputs reached pc running

#print axioms complete_loop
end HopperMatmulParam
