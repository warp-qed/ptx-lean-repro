import Kernels.AmpereTiledMatmul.NativeMmaHistoryFrameProof
import Kernels.AmpereTiledMatmul.NativeAccumulationProductFrameProof
import Kernels.AmpereTiledMatmul.NativeLowRegisterFrameProof
import Kernels.AmpereTiledMatmul.NativeEntryRegisterFrameProof
import Kernels.AmpereTiledMatmul.NativeGraphMatrixRowFrameProof
import Kernels.AmpereTiledMatmul.KLoopOutputControlProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem actual_active_output_entry_with_history (p : Params) (profile : MachineProfile)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    ∃ (outputEntry : MachineState) (last : Fin 4 → ℝ),
      runNative p profile thread larger (e.execution.oracle thread) (77+15*(p.k.toNat/16))=outputEntry ∧
      outputEntry.pc=90 ∧ outputEntry.status=.running ∧
      OutputAddressRegisters p thread p.n p.c outputEntry ∧
      LoopRegisters p thread (launchReadParams p)
        (pointerAt (aCopySource p thread p.n p.k p.a) (p.k.toNat/16))
        (pointerAt (bCopySource p thread p.n p.k p.b) (p.k.toNat/16))
        (counterAt 0 (p.k.toNat/16)) last outputEntry ∧
      AccumulationHistory p profile initial larger extension e w thread 75 (fun _=>0) (p.k.toNat/16) last := by
  obtain ⟨s,runStart,pcStart,statusStart,regsStart,_⟩:=
    actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  have entry:=actual_active_entry_normal_form p larger extension profile thread (e.execution.oracle thread) active
  have hn : (runNative p profile thread larger (e.execution.oracle thread) 6).registers 2=
      some (.bits 32 p.n):=parameter_registers p larger extension profile thread (e.execution.oracle thread) 4
  have hc : (runNative p profile thread larger (e.execution.oracle thread) 6).registers 27=
      some (.bits 64 p.c):=parameter_registers p larger extension profile thread (e.execution.oracle thread) 2
  have startOutput : OutputAddressRegisters p thread p.n p.c s:=by
    rw [←runStart,entry]
    exact shared_initial_output_registers p thread p.m p.n p.k p.a p.b p.c _ active hn hc
  have allActive : ∀ earlier,earlier<p.k.toNat/16 →
      loopInactive (counterAt 0 earlier) (launchReadParams p).k=false:=by
    intro earlier before
    exact loop_active_before_tiles p.k earlier before
  obtain ⟨next,last,runNext,pcNext,statusNext,regsNext,history⟩:=
    actual_active_mma_history p profile initial larger extension e
      (extended_kernel_admitted p profile initial a b pre larger extension) complete w constraints thread 75
      (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart (p.k.toNat/16) allActive
  have frame (register : Register) (low : register≤32) (nonpredicate : register≠0)
      (noncounter : register≠20) : next.registers register=s.registers register:=by
    have kept:=actual_history_low_register_frame p larger extension profile thread (e.execution.oracle thread) (e.execution.steps thread)
      75 (complete thread) (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart
      register low nonpredicate noncounter (p.k.toNat/16) allActive
    rw [runNext] at kept
    exact kept
  have nextOutput : OutputAddressRegisters p thread p.n p.c next:=
    ⟨(frame 7 (by decide) (by decide) (by decide)).trans startOutput.lane,
     (frame 31 (by decide) (by decide) (by decide)).trans startOutput.row,
     (frame 32 (by decide) (by decide) (by decide)).trans startOutput.column,
     (frame 2 (by decide) (by decide) (by decide)).trans startOutput.columns,
     (frame 27 (by decide) (by decide) (by decide)).trans startOutput.destination⟩
  let outputEntry:=loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k
  have inactive:=loop_inactive_at_tile_count p.k pre.innerDivisible
  have runGuard:=loop_guard_at_visit p larger profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regsNext runNext pcNext statusNext
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  have pc : outputEntry.pc=90:=by
    change (loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k).pc=90
    unfold loopGuarded
    rw [inactive]
    rfl
  have status : outputEntry.status=.running:=
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).1.trans statusNext
  have guardedFrame (register : Register) (nonpredicate : register≠0) :
      outputEntry.registers register=next.registers register:=
    loop_guard_register_frame next (counterAt 0 (p.k.toNat/16)) p.k register nonpredicate
  have outputRegs : OutputAddressRegisters p thread p.n p.c outputEntry:=
    ⟨(guardedFrame 7 (by decide)).trans nextOutput.lane,
     (guardedFrame 31 (by decide)).trans nextOutput.row,
     (guardedFrame 32 (by decide)).trans nextOutput.column,
     (guardedFrame 2 (by decide)).trans nextOutput.columns,
     (guardedFrame 27 (by decide)).trans nextOutput.destination⟩
  exact ⟨outputEntry,last,runGuard,pc,status,outputRegs,
    LoopRegisters.after_guard p thread (launchReadParams p) _ _ _ last next regsNext,history⟩

#print axioms actual_active_output_entry_with_history
end AmpereTiledMatmul.NativeFrame
