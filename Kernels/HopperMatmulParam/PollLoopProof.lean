import Kernels.HopperMatmulParam.PollStepProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A proof trace of the actual two-instruction polling loop. It records each
Oracle answer; it is not an alternative execution or consistency predicate. -/
inductive WaitTrace (p : Params) (thread : ThreadCoord (geometry p))
    (O : Oracle) (counter : BitVec 32) : MachineState → Nat → MachineState → Prop where
  | success (s : MachineState) (answer : O s.query=.scalar (.predicate true)) :
      WaitTrace p thread O counter s 2 (pollResult p thread counter true s)
  | retry (s : MachineState) (count : Nat) (final : MachineState)
      (answer : O s.query=.scalar (.predicate false))
      (tail : WaitTrace p thread O counter (pollResult p thread counter false s) count final) :
      WaitTrace p thread O counter s (count+2) final

private theorem complete_wait_aux (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (counter : BitVec 32) (budget : Nat) :
    ∀ index s,steps-index<budget → WaitInputs counter s →
      runState p profile initial thread O index=s → s.pc=32 → s.status=.running →
      ∃ count final,runState p profile initial thread O (index+count)=final ∧
        WaitTrace p thread O counter s count final ∧ final.pc=34 ∧ final.status=.running := by
  induction budget with
  | zero=>
    intro index s bound inputs reached pc running
    omega
  | succ budget ih=>
    intro index s bound inputs reached pc running
    obtain ⟨success,answer,runNext⟩:=complete_poll_step p initial profile thread O steps index
      complete counter s inputs reached pc running
    have frame:=poll_frame p thread counter success s
    cases success
    · have nextPC : (pollResult p thread counter false s).pc=32 := by
        simpa only [Bool.false_eq_true,reduceIte] using frame.1
      have nextRunning : (pollResult p thread counter false s).status=.running :=
        frame.2.1.trans running
      have futureRunning : (runState p profile initial thread O (index+2)).status=.running := by
        rw [runNext]
        exact nextRunning
      have futureBefore:=MachineState.running_index_before_exit program (geometry p) thread profile
        (memory p initial) O steps (index+2) complete futureRunning
      have remaining : steps-index=(steps-(index+2))+2 := by omega
      have less : steps-(index+2)<budget := by omega
      obtain ⟨count,final,tailRun,tailTrace,finalPC,finalRunning⟩:=
        ih (index+2) (pollResult p thread counter false s) less
          (poll_preserves_inputs p thread counter false s inputs) runNext nextPC nextRunning
      refine ⟨count+2,final,?_,.retry s count final answer tailTrace,finalPC,finalRunning⟩
      have addIndex : index+(count+2)=(index+2)+count := by omega
      rw [addIndex]
      exact tailRun
    · refine ⟨2,pollResult p thread counter true s,runNext,.success s answer,?_,?_⟩
      · simpa only [reduceIte,pc] using frame.1
      · exact frame.2.1.trans running

/-- Completeness supplies a finite successful poll, while permitting every
finite number of failed polls. This theorem does not establish termination. -/
theorem complete_wait_loop (p : Params) (initial : InitialMemory) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (complete : (runState p profile initial thread O steps).status=.exited)
    (counter : BitVec 32) (s : MachineState) (inputs : WaitInputs counter s)
    (reached : runState p profile initial thread O index=s) (pc : s.pc=32) (running : s.status=.running) :
    ∃ count final,runState p profile initial thread O (index+count)=final ∧
      WaitTrace p thread O counter s count final ∧ final.pc=34 ∧ final.status=.running :=
  complete_wait_aux p initial profile thread O steps complete counter (steps-index+1)
    index s (Nat.lt_succ_self _) inputs reached pc running

theorem poll_register_frame (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (s : MachineState)
    (register : Register) (different : register≠1) :
    (pollResult p thread counter success s).registers register=s.registers register := by
  cases success <;>
    simp [pollResult,waitResult,MachineState.write,MachineState.advance,PTX.put,
      different]

theorem WaitTrace.register_frame {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {s final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter s count final)
    (register : Register) (different : register≠1) :
    final.registers register=s.registers register := by
  induction trace with
  | success s answer=>exact poll_register_frame p thread counter true s register different
  | retry s count final answer tail ih=>
    exact ih.trans (poll_register_frame p thread counter false s register different)

#print axioms complete_wait_loop
#print axioms poll_register_frame
#print axioms WaitTrace.register_frame
end HopperMatmulParam
