import Common.Proof.Execution.Trace.RunClockRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Faults and already-stopped states cannot retire extra instructions.
Successful admitted opcodes retire exactly one, including exit. -/
theorem step_instruction_le_next (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (memory : MemoryEnvironment)
    (oracle : Oracle) (instruction : Instruction) (length : Nat)
    (supported : foundationOpcodeReason length instruction.opcode=none) :
    (s.step geometry thread profile memory oracle instruction).instruction≤s.instruction+1:=by
  rcases instruction with ⟨guard,opcode⟩
  cases status : s.status with
  | exited=>simp only [step,status];omega
  | fault fault=>simp only [step,status];omega
  | running=>
    cases guard with
    | none=>
      cases evaluation : s.evalOpcode geometry thread profile memory oracle opcode with
      | error fault=>simp only [step,status,evaluation];omega
      | ok next=>
        have clock:=evalOpcode_instruction s next geometry thread profile memory oracle opcode length supported evaluation
        simp only [step,status,evaluation]
        omega
    | some predicate=>
      cases decision : s.predicate predicate with
      | error fault=>simp only [step,status,decision];omega
      | ok take=>
        cases take with
        | false=>simp only [step,status,decision,advance];omega
        | true=>
          cases evaluation : s.evalOpcode geometry thread profile memory oracle opcode with
          | error fault=>simp only [step,status,decision,evaluation];omega
          | ok next=>
            have clock:=evalOpcode_instruction s next geometry thread profile memory oracle opcode length supported evaluation
            simp only [step,status,decision,evaluation]
            omega

theorem tick_instruction_le_next (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (memory : MemoryEnvironment)
    (oracle : Oracle) (s : MachineState)
    (admission : checkFoundationProgram program=.ok ()) :
    (tick program geometry thread profile memory oracle s).instruction≤s.instruction+1:=by
  cases status : s.status with
  | exited=>simp only [tick,status];omega
  | fault fault=>simp only [tick,status];omega
  | running=>
    cases fetch : program[s.pc]? with
    | none=>simp only [tick,status,fetch];omega
    | some instruction=>
      have supported:foundationOpcodeReason program.length instruction.opcode=none:=
        (checkFoundationProgram_ok_iff program).mp admission instruction
          (List.mem_iff_getElem?.mpr ⟨s.pc,fetch⟩)
      simpa only [tick,status,fetch] using
        step_instruction_le_next s geometry thread profile memory oracle instruction program.length supported

/-- A bound for any finite prefix of any admitted program, without a
termination/fault-free/value hypothesis or an imposed global step limit. -/
theorem run_instruction_le_steps (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (memory : MemoryEnvironment)
    (oracle : Oracle) (admission : checkFoundationProgram program=.ok ()) (steps : Nat) :
    (run program geometry thread profile memory oracle steps).instruction≤steps+1:=by
  induction steps with
  | zero=>exact Nat.le_refl 1
  | succ steps ih=>
    have bound:=tick_instruction_le_next program geometry thread profile memory oracle
      (run program geometry thread profile memory oracle steps) admission
    exact Nat.le_trans bound (Nat.add_le_add_right ih 1)

#print axioms step_instruction_le_next
#print axioms tick_instruction_le_next
#print axioms run_instruction_le_steps
end PTX.Model.MachineState
