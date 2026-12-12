import Frontend.NativeCopyFrameRules
import Frontend.NativeMatrixFrameRules
import Kernels.AmpereTiledMatmul.NativeAllocationFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- Proof-only classification of the original source. It is not consulted
by execution,admission or Consistent. -/
private def frameable : Opcode → Bool
  | .scalar _ | .load _ | .store _ | .cpAsync _ | .ldMatrix _ | .mma16816 _ |
      .barrier _ | .asyncCommit _ | .asyncWait _ | .copyWaitAll => true
  | _ => false

private theorem program_frameable (instruction : Instruction) (member : instruction∈program) :
    frameable instruction.opcode=true := by
  simp only [program,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rfl

private theorem frameable_opcode_success (before after : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends before after) (state next : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) (opcode : Opcode)
    (supported : frameable opcode=true)
    (success : state.evalOpcode geometry thread profile before oracle opcode=.ok next) :
    state.evalOpcode geometry thread profile after oracle opcode=.ok next := by
  cases opcode <;> simp only [frameable,Bool.false_eq_true] at supported
  case asyncCommit family => cases family <;> exact success
  all_goals first
    | exact success
    | exact extension.evalLoad state next geometry thread oracle _ success
    | exact extension.evalStore state next geometry thread _ success
    | exact extension.evalCpAsync state next geometry thread oracle _ success
    | exact extension.evalLdMatrix state next geometry thread oracle _ success

/-- Successful original source instructions retain the entire next state.
Split proof by opcode FAMILY before specializing to Params;this avoids
repeated normalization of the entire original memory layout per instruction. -/
theorem opcode_success (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (state next : MachineState) (thread : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle) (instruction : Instruction)
    (member : instruction∈program)
    (success : state.evalOpcode (geometry p) thread profile (memory p) oracle instruction.opcode=.ok next) :
    state.evalOpcode (geometry p) thread profile larger oracle instruction.opcode=.ok next :=
  frameable_opcode_success (memory p) larger extension state next (geometry p) thread profile oracle
    instruction.opcode (program_frameable instruction member) success

/-- Any original nonfaulting step remains byte/state exact. This lemma is
used below for complete ORIGINAL runs;it does not infer backward acceptance
of arbitrary newly allocated Oracle-selected ldmatrix source addresses. -/
theorem step_of_nonfaulting (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (state : MachineState) (thread : ThreadCoord (geometry p))
    (profile : MachineProfile) (oracle : Oracle) (instruction : Instruction)
    (member : instruction∈program)
    (healthy : ∀ fault,(state.step (geometry p) thread profile (memory p) oracle instruction).status≠.fault fault) :
    state.step (geometry p) thread profile larger oracle instruction=
      state.step (geometry p) thread profile (memory p) oracle instruction := by
  cases status : state.status with
  | exited => simp [MachineState.step,status]
  | fault fault => simp [MachineState.step,status]
  | running =>
    rcases instruction with ⟨guard,opcode⟩
    cases guard with
    | none =>
      cases evaluation : state.evalOpcode (geometry p) thread profile (memory p) oracle opcode with
      | error fault =>
        have contradiction := healthy fault
        simp [MachineState.step,status,evaluation] at contradiction
      | ok next =>
        have transported := opcode_success p larger extension state next thread profile oracle ⟨none,opcode⟩ member evaluation
        simp [MachineState.step,status,evaluation,transported]
    | some predicate =>
      cases decision : state.predicate predicate with
      | error fault =>
        have contradiction := healthy fault
        simp [MachineState.step,status,decision] at contradiction
      | ok active =>
        cases active with
        | false => simp [MachineState.step,status,decision]
        | true =>
          cases evaluation : state.evalOpcode (geometry p) thread profile (memory p) oracle opcode with
          | error fault =>
            have contradiction := healthy fault
            simp [MachineState.step,status,decision,evaluation] at contradiction
          | ok next =>
            have transported := opcode_success p larger extension state next thread profile oracle ⟨some predicate,opcode⟩ member evaluation
            simp [MachineState.step,status,decision,evaluation,transported]

#print axioms opcode_success
#print axioms step_of_nonfaulting
end AmpereTiledMatmul.NativeFrame
