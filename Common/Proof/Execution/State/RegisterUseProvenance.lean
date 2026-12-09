import Common.Proof.Execution.Trace.RunClockRules
namespace PTX.Model.ExecutionCandidate

/-- Actual source and state behind register-use metadata. Failed/skipped
metadata entries cannot fabricate a successful register access. -/
theorem registerUseAt_source {launch : KernelLaunch} (e : ExecutionCandidate launch)
    (thread : ThreadCoord launch.geometry) (index : Nat) (use : InstructionRegisterUse)
    (found : e.registerUseAt thread index=some use) :
    index<e.steps thread ∧
      (MachineState.run launch.program launch.geometry thread launch.profile launch.memory
        (e.oracle thread) index).status=.running ∧
      ∃ instruction,
        launch.program[(MachineState.run launch.program launch.geometry thread launch.profile launch.memory
          (e.oracle thread) index).pc]?=some instruction ∧
        use.pc=(MachineState.run launch.program launch.geometry thread launch.profile launch.memory
          (e.oracle thread) index).pc ∧
        use.ordinaryFootprint=instruction.ordinaryRegisterFootprint
          (MachineState.run launch.program launch.geometry thread launch.profile launch.memory
            (e.oracle thread) index) := by
  by_cases before : index<e.steps thread
  · refine ⟨before,?_⟩
    simp only [registerUseAt,before,reduceIte] at found
    cases status : (MachineState.run launch.program launch.geometry thread launch.profile launch.memory
        (e.oracle thread) index).status with
    | exited=>simp [status] at found
    | fault fault=>simp [status] at found
    | running=>
      refine ⟨rfl,?_⟩
      cases fetch : launch.program[(MachineState.run launch.program launch.geometry thread launch.profile
          launch.memory (e.oracle thread) index).pc]? with
      | none=>simp [status,fetch] at found
      | some instruction=>
        cases nextStatus : (MachineState.tick launch.program launch.geometry thread launch.profile launch.memory
            (e.oracle thread) (MachineState.run launch.program launch.geometry thread launch.profile launch.memory
              (e.oracle thread) index)).status
        all_goals first
          | solve | simp [status,fetch,nextStatus] at found
          | solve |
            simp only [status,fetch,nextStatus,Option.some.injEq] at found
            subst use
            exact ⟨instruction,rfl,rfl,rfl⟩
  · simp [registerUseAt,before] at found

#print axioms registerUseAt_source
end PTX.Model.ExecutionCandidate
