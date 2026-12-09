import Common.Proof.Execution.Trace.OpcodeClockRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem step_instruction_of_running (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (memory : MemoryEnvironment)
    (oracle : Oracle) (instruction : Instruction) (length : Nat)
    (supported : foundationOpcodeReason length instruction.opcode=none)
    (running : (s.step geometry thread profile memory oracle instruction).status=.running) :
    s.status=.running ∧
      (s.step geometry thread profile memory oracle instruction).instruction=s.instruction+1 := by
  rcases instruction with ⟨guard,opcode⟩
  cases status : s.status with
  | exited=>simp [step,status] at running
  | fault fault=>simp [step,status] at running
  | running=>
    refine ⟨rfl,?_⟩
    cases guard with
    | none=>
      cases evaluation : s.evalOpcode geometry thread profile memory oracle opcode with
      | error fault=>simp [step,status,evaluation] at running
      | ok next=>
        simpa only [step,status,evaluation] using
          evalOpcode_instruction s next geometry thread profile memory oracle opcode length supported evaluation
    | some predicate=>
      cases decision : s.predicate predicate with
      | error fault=>simp [step,status,decision] at running
      | ok take=>
        cases take with
        | false=>simp [step,status,decision,advance]
        | true=>
          cases evaluation : s.evalOpcode geometry thread profile memory oracle opcode with
          | error fault=>simp [step,status,decision,evaluation] at running
          | ok next=>
            simpa only [step,status,decision,evaluation] using
              evalOpcode_instruction s next geometry thread profile memory oracle opcode length supported evaluation

theorem tick_instruction_of_running (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (memory : MemoryEnvironment)
    (oracle : Oracle) (s : MachineState)
    (admission : checkFoundationProgram program=.ok ())
    (running : (tick program geometry thread profile memory oracle s).status=.running) :
    s.status=.running ∧
      (tick program geometry thread profile memory oracle s).instruction=s.instruction+1 := by
  cases status : s.status with
  | exited=>simp [tick,status] at running
  | fault fault=>simp [tick,status] at running
  | running=>
    cases fetch : program[s.pc]? with
    | none=>simp [tick,status,fetch] at running
    | some instruction=>
      have supported:foundationOpcodeReason program.length instruction.opcode=none :=
        (checkFoundationProgram_ok_iff program).mp admission instruction
          (List.mem_iff_getElem?.mpr ⟨s.pc,fetch⟩)
      have active : (s.step geometry thread profile memory oracle instruction).status=.running := by
        simpa only [tick,status,fetch] using running
      have frame:=step_instruction_of_running s geometry thread profile memory oracle instruction
        program.length supported active
      exact ⟨rfl,by simpa only [tick,status,fetch] using frame.2⟩

/-- Any still-running admitted prefix has retired exactly its preceding
steps. Completion/termination and memory-value assumptions are unnecessary. -/
theorem run_instruction_of_running (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (memory : MemoryEnvironment)
    (oracle : Oracle) (admission : checkFoundationProgram program=.ok ()) (index : Nat)
    (running : (run program geometry thread profile memory oracle index).status=.running) :
    (run program geometry thread profile memory oracle index).instruction=index+1 := by
  induction index with
  | zero=>rfl
  | succ index ih=>
    have frame:=tick_instruction_of_running program geometry thread profile memory oracle
      (run program geometry thread profile memory oracle index) admission running
    have before:=ih frame.1
    change (tick program geometry thread profile memory oracle
      (run program geometry thread profile memory oracle index)).instruction=_
    rw [frame.2,before]

#print axioms step_instruction_of_running
#print axioms tick_instruction_of_running
#print axioms run_instruction_of_running
end PTX.Model.MachineState

namespace PTX.Model.ExecutionCandidate
theorem registerUseAt_instruction {launch : KernelLaunch} (e : ExecutionCandidate launch)
    (admission : checkFoundationProgram launch.program=.ok ())
    (thread : ThreadCoord launch.geometry) (index : Nat) (use : InstructionRegisterUse)
    (found : e.registerUseAt thread index=some use) :
    use.dynamicInstruction=index+1 := by
  by_cases before : index<e.steps thread
  · simp only [registerUseAt,before,reduceIte] at found
    cases status : (MachineState.run launch.program launch.geometry thread launch.profile launch.memory
        (e.oracle thread) index).status with
    | exited=>simp [status] at found
    | fault fault=>simp [status] at found
    | running=>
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
            exact MachineState.run_instruction_of_running launch.program launch.geometry thread launch.profile
              launch.memory (e.oracle thread) admission index status
  · simp [registerUseAt,before] at found

#print axioms registerUseAt_instruction
end PTX.Model.ExecutionCandidate
