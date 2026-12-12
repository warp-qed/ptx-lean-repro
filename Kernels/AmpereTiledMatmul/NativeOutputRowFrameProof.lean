import Kernels.AmpereTiledMatmul.NativeEntryRegisterFrameProof
import Common.Proof.Execution.State.ScalarMatrixEventRules

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

private theorem output_body_fetch (pc : Nat) (lower : 90≤pc) (upper : pc<108) :
    (∃ op,program[pc]?=some ⟨none,.scalar op⟩ ∧
      MachineState.scalarNextPC op pc=pc+1 ∧
      MachineState.scalarNextStatus op .running=.running) ∨
    (∃ store,program[pc]?=some ⟨none,.store store⟩) := by
  have casesPC : pc=90 ∨ pc=91 ∨ pc=92 ∨ pc=93 ∨ pc=94 ∨ pc=95 ∨ pc=96 ∨ pc=97 ∨
      pc=98 ∨ pc=99 ∨ pc=100 ∨ pc=101 ∨ pc=102 ∨ pc=103 ∨ pc=104 ∨ pc=105 ∨ pc=106 ∨ pc=107 := by omega
  rcases casesPC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact Or.inl ⟨_,rfl,rfl,rfl⟩
    | exact Or.inr ⟨_,rfl⟩

/-- A successful original output instruction cannot add an ldmatrix event.
Only its actual evaluator is used, so no expected output values or register
contents need to be assumed to recover row provenance. -/
theorem output_body_step (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runNative p profile thread larger O steps).status=.exited)
    (s : MachineState) (hstart : runNative p profile thread larger O index=s)
    (running : s.status=.running) (lower : 90≤s.pc) (upper : s.pc<108)
    (old : ActualMatrixRows p thread s) :
    ∃ next,runNative p profile thread larger O (index+1)=next ∧
      next.pc=s.pc+1 ∧ next.status=.running ∧ ActualMatrixRows p thread next := by
  have actualRunning : (runNative p profile thread larger O index).status=.running:=by rw [hstart];exact running
  have before:=MachineState.running_index_before_exit program (geometry p) thread profile larger O
    steps index hexit actualRunning
  rcases output_body_fetch s.pc lower upper with ⟨op,fetch,pc,status⟩ | ⟨store,fetch⟩
  · obtain ⟨next,eval,run⟩:=MachineState.run_unconditional_opcode_success_of_exit
      program (geometry p) thread profile larger O steps index (.scalar op) hexit before
      actualRunning (by change program[(runNative p profile thread larger O index).pc]?=_;rw [hstart];exact fetch)
    change (runNative p profile thread larger O index).evalScalar (geometry p) thread profile O op=.ok next at eval
    rw [hstart] at eval
    have frame:=MachineState.evalScalar_control_frame s next (geometry p) thread profile O op eval
    refine ⟨next,run,frame.1.trans pc,?_,?_⟩
    · rw [frame.2.2,running];exact status
    · intro event record member kind
      exact old event record
        (MachineState.evalScalar_no_new_ldMatrix s next (geometry p) thread profile O op eval event record member kind) kind
  · obtain ⟨next,eval,run⟩:=MachineState.run_unconditional_opcode_success_of_exit
      program (geometry p) thread profile larger O steps index (.store store) hexit before
      actualRunning (by change program[(runNative p profile thread larger O index).pc]?=_;rw [hstart];exact fetch)
    change (runNative p profile thread larger O index).evalStore (geometry p) thread larger store=.ok next at eval
    rw [hstart] at eval
    have frame:=MachineState.evalStore_state_frame s next (geometry p) thread larger store eval
    refine ⟨next,run,frame.1,frame.2.2.2.1.trans running,?_⟩
    obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,_,_,_,_,nextState⟩:=
      MachineState.evalStore_data_provenance s next (geometry p) thread larger store eval
    intro event record member kind
    rw [nextState] at member
    change event∈s.events++[_] at member
    rcases List.mem_append.mp member with member | fresh
    · exact old event record member kind
    · simp only [List.mem_singleton] at fresh
      subst event;cases kind

theorem exited_states_equal (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (left right : Nat)
    (leftExit : (runNative p profile thread larger O left).status=.exited)
    (rightExit : (runNative p profile thread larger O right).status=.exited) :
    runNative p profile thread larger O left=runNative p profile thread larger O right := by
  rcases Nat.le_total left right with bound | bound
  · have frozen:=MachineState.run_after_exit program (geometry p) thread profile larger O left (right-left) leftExit
    rw [Nat.add_sub_of_le bound] at frozen
    exact frozen.symm
  · have frozen:=MachineState.run_after_exit program (geometry p) thread profile larger O right (left-right) rightExit
    rw [Nat.add_sub_of_le bound] at frozen
    exact frozen

/-- Once the real loop guard reaches the output block, all remaining actual
instructions preserve the complete matrix-row provenance invariant. -/
theorem output_complete_matrix_rows (p : Params) (larger : MemoryEnvironment) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runNative p profile thread larger O steps).status=.exited)
    (s : MachineState) (hstart : runNative p profile thread larger O index=s)
    (hpc : s.pc=90) (running : s.status=.running) (old : ActualMatrixRows p thread s) :
    ActualMatrixRows p thread (runNative p profile thread larger O steps) := by
  have prefixRun : ∀ count,count≤18 →
      (runNative p profile thread larger O (index+count)).pc=90+count ∧
      (runNative p profile thread larger O (index+count)).status=.running ∧
      ActualMatrixRows p thread (runNative p profile thread larger O (index+count)) := by
    intro count
    induction count with
    | zero=>intro _;simpa only [Nat.add_zero,hstart] using And.intro hpc (And.intro running old)
    | succ count ih=>
      intro bound
      obtain ⟨pc,status,rows⟩:=ih (by omega)
      obtain ⟨next,runNext,pcNext,statusNext,rowsNext⟩:=output_body_step p larger profile thread O steps
        (index+count) hexit _ rfl status (by omega) (by omega) rows
      have time : index+(count+1)=index+count+1:=by omega
      rw [time,runNext]
      exact ⟨by omega,statusNext,rowsNext⟩
  obtain ⟨pc18,status18,rows18⟩:=prefixRun 18 (by decide)
  let last:=runNative p profile thread larger O (index+18)
  have runExit : runNative p profile thread larger O (index+19)=exitResult p thread last := by
    have time : index+19=index+18+1:=by omega
    rw [time]
    exact MachineState.run_step_of_eval program (geometry p) thread profile larger O (index+18)
      last (exitResult p thread last) (.scalar .exit) rfl status18 (by rw [pc18];rfl) (by
        simp [exitResult,MachineState.evalOpcode,MachineState.evalScalar,MachineState.advance,
          geometry,LaunchGeometry.threadId,pure,Except.pure])
  have exit19 : (runNative p profile thread larger O (index+19)).status=.exited:=by rw [runExit];rfl
  rw [exited_states_equal p larger profile thread O steps (index+19) hexit exit19,runExit]
  exact matrix_rows_exit p thread last rows18

#print axioms output_body_step
#print axioms output_complete_matrix_rows
end AmpereTiledMatmul.NativeFrame
