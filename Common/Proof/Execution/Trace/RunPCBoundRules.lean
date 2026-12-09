import Common.Proof.Execution.Trace.OpcodePCRules
namespace PTX.Model.MachineState
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem step_pc_lower_bound (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (memory : MemoryEnvironment)
    (oracle : Oracle) (instruction : Instruction) (length cut : Nat)
    (supported : foundationOpcodeReason length instruction.opcode=none)
    (lower : cut≤s.pc) (target : cut≤opcodeNextPC instruction.opcode s.pc) :
    cut≤(s.step geometry thread profile memory oracle instruction).pc := by
  rcases instruction with ⟨guard,opcode⟩
  cases status : s.status with
  | exited=>simpa [step,status] using lower
  | fault fault=>simpa [step,status] using lower
  | running=>
    cases guard with
    | none=>
      cases evaluation : s.evalOpcode geometry thread profile memory oracle opcode with
      | error fault=>simpa [step,status,evaluation] using lower
      | ok next=>
        have frame:=evalOpcode_pc s next geometry thread profile memory oracle opcode length supported evaluation
        simpa only [step,status,evaluation,frame] using target
    | some predicate=>
      cases decision : s.predicate predicate with
      | error fault=>simpa [step,status,decision] using lower
      | ok take=>
        cases take with
        | false=>simp only [step,status,decision,advance];omega
        | true=>
          cases evaluation : s.evalOpcode geometry thread profile memory oracle opcode with
          | error fault=>simpa [step,status,decision,evaluation] using lower
          | ok next=>
            have frame:=evalOpcode_pc s next geometry thread profile memory oracle opcode length supported evaluation
            simpa only [step,status,decision,evaluation,frame] using target

/-- A source CFG suffix remains closed even when a later instruction faults
or exits. This is a property of the existing interpreter, not an admission rule. -/
theorem tick_pc_lower_bound (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (memory : MemoryEnvironment)
    (oracle : Oracle) (s : MachineState) (cut : Nat)
    (admission : checkFoundationProgram program=.ok ())
    (closed : ∀ pc instruction,program[pc]?=some instruction → cut≤pc →
      cut≤opcodeNextPC instruction.opcode pc)
    (lower : cut≤s.pc) :
    cut≤(tick program geometry thread profile memory oracle s).pc := by
  cases status : s.status with
  | exited=>simpa [tick,status] using lower
  | fault fault=>simpa [tick,status] using lower
  | running=>
    cases fetch : program[s.pc]? with
    | none=>simpa [tick,status,fetch] using lower
    | some instruction=>
      have supported:foundationOpcodeReason program.length instruction.opcode=none :=
        (checkFoundationProgram_ok_iff program).mp admission instruction
          (List.mem_iff_getElem?.mpr ⟨s.pc,fetch⟩)
      simpa only [tick,status,fetch] using
        step_pc_lower_bound s geometry thread profile memory oracle instruction program.length cut
          supported lower (closed s.pc instruction fetch lower)

theorem run_pc_lower_bound (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (memory : MemoryEnvironment)
    (oracle : Oracle) (cut first last : Nat)
    (admission : checkFoundationProgram program=.ok ())
    (closed : ∀ pc instruction,program[pc]?=some instruction → cut≤pc →
      cut≤opcodeNextPC instruction.opcode pc)
    (ordered : first≤last)
    (lower : cut≤(run program geometry thread profile memory oracle first).pc) :
    cut≤(run program geometry thread profile memory oracle last).pc := by
  obtain ⟨extra,rfl⟩:=Nat.exists_eq_add_of_le ordered
  induction extra with
  | zero=>simpa using lower
  | succ extra ih=>
    exact tick_pc_lower_bound program geometry thread profile memory oracle
      (run program geometry thread profile memory oracle (first+extra)) cut admission closed (ih (by omega))

#print axioms step_pc_lower_bound
#print axioms tick_pc_lower_bound
#print axioms run_pc_lower_bound
end PTX.Model.MachineState
