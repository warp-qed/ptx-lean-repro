import Kernels.AmpereTiledMatmul.NativeIterationReplayFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- The actual deterministic entry is identical before and after extending
allocation. This does not require completion in the original memory. -/
theorem active_entry_eq (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle)
    (active : tileInactive p thread p.m p.n=false) :
    runState p profile thread O 75=runNative p profile thread larger O 75 := by
  have identity : Source.NativeMemoryExtends (memory p) (memory p):=⟨rfl,rfl,fun _ _ same=>same⟩
  have parameters : runNative p profile thread (memory p) O 6=runNative p profile thread larger O 6:=by
    rw [actual_parameter_prefix p (memory p) identity profile thread O 6 (by decide),
      actual_parameter_prefix p larger extension profile thread O 6 (by decide)]
  change runNative p profile thread (memory p) O 75=_
  rw [actual_active_entry_normal_form p (memory p) identity profile thread O active,
    actual_active_entry_normal_form p larger extension profile thread O active,parameters]

/-- Replay all actual K iterations using the original Pre and the SAME
complete enlarged candidate/witness. No expected Oracle or strengthened Pre. -/
theorem actual_history_replay (p : Params) (c : Witness.ActiveInput p) (profile : MachineProfile)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile c.initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    ∀ count,count≤p.k.toNat/16 →
      runState p profile c.thread (e.execution.oracle c.thread) (75+15*count)=
        runNative p profile c.thread larger (e.execution.oracle c.thread) (75+15*count) := by
  obtain ⟨entry,runEntry,pcEntry,statusEntry,regsEntry,_⟩:=
    actual_active_entry p larger extension profile c.thread (e.execution.oracle c.thread) c.active
  intro count
  induction count with
  | zero=>
    intro _
    simpa only [Nat.mul_zero,Nat.add_zero] using
      active_entry_eq p larger extension profile c.thread (e.execution.oracle c.thread) c.active
  | succ count ih=>
    intro bound
    have previous:=ih (by omega)
    obtain ⟨state,accumulator,runStateHere,pc,status,regs,_⟩:=
      actual_active_history p larger extension profile c.thread (e.execution.oracle c.thread)
        (e.execution.steps c.thread) 75 (complete c.thread) (launchReadParams p)
        _ _ 0 (fun _=>0) entry runEntry pcEntry statusEntry regsEntry count (by
          intro earlier before;exact loop_active_before_tiles p.k earlier (by omega))
    let slice : Fin (p.k.toNat/16):=⟨count,by omega⟩
    have replay:=actual_iteration_replay p c profile larger extension e complete w constraints slice
      (75+15*count) accumulator state runStateHere (previous.trans runStateHere) pc status regs
    have time : 75+15*count+15=75+15*(count+1):=by omega
    simpa only [time] using replay

#print axioms active_entry_eq
#print axioms actual_history_replay
end AmpereTiledMatmul.NativeFrame
