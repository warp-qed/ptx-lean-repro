import Kernels.AmpereTiledMatmul.NativeMatrixDataCoverageFrameProof
import Frontend.NativeMatrixReverseFrameRules
import Common.Proof.Execution.Collectives.LdMatrixExecutionRules

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Reverse an actual matrix instruction of a completed enlarged candidate
using the SAME unified matching witness. Extra allocations cannot supply a
new acceptable source: every actual scalar read is tied to its real supplier
and the original shared allocation. The entire next state is preserved. -/
theorem actual_matrix_opcode_reverse (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (divisible : 16∣p.k.toNat) (warps : p.warps≤32)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (index : Nat) (s next : MachineState)
    (run : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (running : s.status=.running) (spec : LdMatrixInstruction)
    (form : (spec=loadAInstruction ∧ s.pc=82) ∨ (spec=loadBInstruction ∧ s.pc=83))
    (fetch : program[s.pc]?=some ⟨none,.ldMatrix spec⟩)
    (eval : s.evalLdMatrix (geometry p) thread larger (e.execution.oracle thread) spec=.ok next) :
    s.evalLdMatrix (geometry p) thread (memory p) (e.execution.oracle thread) spec=.ok next := by
  obtain ⟨data,valid⟩:=MachineState.evalLdMatrix_data_provenance s next (geometry p) thread larger
    (e.execution.oracle thread) spec eval
  obtain ⟨id,found⟩:=MachineState.completed_run_ldMatrix_event e program_admitted complete thread index
    s next spec data valid run running fetch w.rf w.co w.sc
  apply extension.evalLdMatrix_reverse_of_data s next (geometry p) thread (e.execution.oracle thread) spec data valid
  · rcases form with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  · rcases form with ⟨rfl,pc⟩ | ⟨rfl,pc⟩
    · exact actual_matrix_data_original_coverage p profile initial larger extension divisible warps e complete
        w constraints thread s next loadAInstruction data valid rfl false pc id found
    · exact actual_matrix_data_original_coverage p profile initial larger extension divisible warps e complete
        w constraints thread s next loadBInstruction data valid rfl true pc id found

#print axioms actual_matrix_opcode_reverse
end AmpereTiledMatmul.NativeFrame
