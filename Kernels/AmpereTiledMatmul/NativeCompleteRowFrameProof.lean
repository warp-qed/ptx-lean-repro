import Kernels.AmpereTiledMatmul.NativeOutputRowFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every ldmatrix record in an actual completed enlarged run has the source
row supplied by its real lane. This uses only source control, immutable
parameters and the original K-divisibility condition; no matrix-product or
old-layout correctness theorem is used to justify collective source addresses. -/
theorem complete_matrix_rows (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (hexit : (runNative p profile thread larger O steps).status=.exited)
    (divisible : 16∣p.k.toNat) :
    ActualMatrixRows p thread (runNative p profile thread larger O steps) := by
  cases active : tileInactive p thread p.m p.n with
  | true=>
    have control:=parameter_control p larger extension profile thread O
    have dispatchRun:=actual_dispatch p larger extension profile thread O
    have run21:=inactive_actual_exit p larger extension profile thread O p.m p.n
      _ control.2 active dispatchRun
    have exit21 : (runNative p profile thread larger O 21).status=.exited:=by rw [run21];rfl
    rw [exited_states_equal p larger profile thread O steps 21 hexit exit21,run21]
    apply matrix_rows_exit
    exact matrix_rows_events_eq p thread _ _ (parameter_matrix_rows p larger extension profile thread O)
      (dispatch_frame p thread p.m p.n _).2.2.1
  | false=>
    obtain ⟨entry,runEntry,pcEntry,statusEntry,regsEntry,rowsEntry⟩:=
      actual_active_entry p larger extension profile thread O active
    obtain ⟨last,accumulator,runLast,pcLast,statusLast,regsLast,rowsLast⟩:=
      actual_active_history p larger extension profile thread O steps 75 hexit (launchReadParams p)
        _ _ 0 (fun _=>0) entry runEntry pcEntry statusEntry regsEntry (p.k.toNat/16)
        (by intro earlier bound;exact loop_active_before_tiles p.k earlier bound)
    have runGuard:=loop_guard_at_visit p larger profile thread O (75+15*(p.k.toNat/16))
      (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16)) accumulator last regsLast runLast pcLast statusLast
    let guarded:=loopGuarded last (counterAt 0 (p.k.toNat/16)) p.k
    have guardFrame:=loop_guard_control last (counterAt 0 (p.k.toNat/16)) p.k
    have pcGuard : guarded.pc=90:=by
      simp only [guarded,loopGuarded,loop_inactive_at_tile_count p.k divisible,reduceIte]
    have statusGuard : guarded.status=.running:=guardFrame.1.trans statusLast
    have rowsGuard : ActualMatrixRows p thread guarded:=
      matrix_rows_events_eq p thread last guarded (rowsLast rowsEntry) guardFrame.2.2.2.1
    exact output_complete_matrix_rows p larger profile thread O steps
      (75+15*(p.k.toNat/16)+2) hexit guarded runGuard pcGuard statusGuard rowsGuard

#print axioms complete_matrix_rows
end AmpereTiledMatmul.NativeFrame
