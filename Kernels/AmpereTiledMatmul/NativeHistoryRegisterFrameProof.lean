import Kernels.AmpereTiledMatmul.NativeIterationRegisterFrameProof
import Kernels.AmpereTiledMatmul.HistoryProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- The actual enlarged execution preserves its source register and row
invariants across any finite active K history. This statement requires no
expected matrix values and no original-memory completion assumption. -/
theorem actual_active_history (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps index : Nat)
    (hexit : (runNative p profile thread larger O steps).status=.exited)
    (inputs : ReadParams) (a b : BitVec 64) (counter : Word) (accumulator : Fin 4 → ℝ)
    (s : MachineState) (hstart : runNative p profile thread larger O index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs a b counter accumulator s) :
    ∀ count,(∀ earlier,earlier<count → loopInactive (counterAt counter earlier) inputs.k=false) →
      ∃ (next : MachineState) (last : Fin 4 → ℝ),
        runNative p profile thread larger O (index+15*count)=next ∧
        next.pc=75 ∧ next.status=.running ∧
        LoopRegisters p thread inputs (pointerAt a count) (pointerAt b count)
          (counterAt counter count) last next ∧
        (ActualMatrixRows p thread s → ActualMatrixRows p thread next) := by
  intro count
  induction count with
  | zero=>
    intro _
    exact ⟨s,accumulator,by simpa only [Nat.mul_zero,Nat.add_zero] using hstart,
      hpc,hs,regs,fun old=>old⟩
  | succ count ih=>
    intro active
    obtain ⟨previous,previousAccumulator,runPrevious,pcPrevious,statusPrevious,regsPrevious,rowsPrevious⟩:=
      ih (by intro earlier bound;exact active earlier (by omega))
    obtain ⟨next,last,runNext,pcNext,statusNext,regsNext,rowsNext⟩:=
      actual_iteration_registers_and_rows p larger extension profile thread O steps
        (index+15*count) hexit inputs (pointerAt a count) (pointerAt b count)
        (counterAt counter count) previousAccumulator previous runPrevious pcPrevious
        statusPrevious regsPrevious (active count (by omega))
    have time : index+15*count+15=index+15*(count+1) := by omega
    rw [time] at runNext
    exact ⟨next,last,runNext,pcNext,statusNext,regsNext,fun old=>rowsNext (rowsPrevious old)⟩

#print axioms actual_active_history
end AmpereTiledMatmul.NativeFrame
