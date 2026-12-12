import Kernels.AmpereTiledMatmul.NativeOriginalObservedFrameProof
import Kernels.AmpereTiledMatmul.GlobalWriteLoopProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section SourceWrites
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

/-- Reuse the original per-iteration source proof through actual run
equality and original completion. This proof requires no original Consistent
witness and does not project any memory-law applicability guard. -/
theorem iteration_global_writes_inherited (thread : ThreadCoord (geometry p)) (index : Nat)
    (inputs : ReadParams) (sourceA sourceB : BitVec 64) (counter : Word)
    (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs sourceA sourceB counter accumulator s)
    (active : loopInactive counter inputs.k=false) :
    GlobalWritesFrom p s (runNative p profile thread larger (e.execution.oracle thread) (index+15)) := by
  let original:=originalObserved p profile initial a b pre larger e
  have originalComplete:=originalObserved_complete p profile initial a b pre larger extension e complete w constraints
  have oldStart:=(completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread index).trans hstart
  have inherited:=Verification.actual_iteration_global_writes_inherited p profile initial original originalComplete
    thread index inputs sourceA sourceB counter accumulator s oldStart hpc hs regs active
  change GlobalWritesFrom p s (runState p profile thread (e.execution.oracle thread) (index+15)) at inherited
  rw [completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (index+15)] at inherited
  exact inherited

theorem history_global_writes_inherited (thread : ThreadCoord (geometry p)) (index : Nat)
    (inputs : ReadParams) (sourceA sourceB : BitVec 64) (counter : Word)
    (accumulator : Fin 4 → ℝ) (s : MachineState)
    (hstart : runNative p profile thread larger (e.execution.oracle thread) index=s)
    (hpc : s.pc=75) (hs : s.status=.running)
    (regs : LoopRegisters p thread inputs sourceA sourceB counter accumulator s) :
    ∀ count,(∀ earlier,earlier<count → loopInactive (counterAt counter earlier) inputs.k=false) →
      GlobalWritesFrom p s (runNative p profile thread larger (e.execution.oracle thread) (index+15*count)) := by
  intro count
  induction count with
  | zero=>intro _;rw [Nat.mul_zero,Nat.add_zero,hstart];exact GlobalWritesFrom.refl p s
  | succ count ih=>
    intro active
    have previous:=ih (by intro earlier bound;exact active earlier (by omega))
    obtain ⟨state,last,runHere,pc,status,regsHere,_⟩:=actual_active_history p larger extension profile thread
      (e.execution.oracle thread) (e.execution.steps thread) index (complete thread) inputs sourceA sourceB
      counter accumulator s hstart hpc hs regs count (by intro earlier bound;exact active earlier (by omega))
    have next:=iteration_global_writes_inherited p profile initial a b pre larger extension e complete w constraints
      thread (index+15*count) inputs (pointerAt sourceA count) (pointerAt sourceB count)
      (counterAt counter count) last state runHere pc status regsHere (active count (by omega))
    have time : index+15*count+15=index+15*(count+1):=by omega
    rw [time] at next
    rw [runHere] at previous
    exact GlobalWritesFrom.trans p previous next

omit pre complete constraints
theorem parameter_no_global_writes (thread : ThreadCoord (geometry p)) :
    NoGlobalWrites p (runNative p profile thread larger (e.execution.oracle thread) 6) := by
  rw [actual_parameter_prefix p larger extension profile thread (e.execution.oracle thread) 6 (by decide)]
  exact parameter_prefix_no_global_writes p thread (parameterArguments p) 6 (by decide)

theorem active_entry_no_global_writes (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    NoGlobalWrites p (runNative p profile thread larger (e.execution.oracle thread) 75) := by
  rw [actual_active_entry_normal_form p larger extension profile thread (e.execution.oracle thread) active]
  let s6:=runNative p profile thread larger (e.execution.oracle thread) 6
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  exact no_global_writes_of_events_eq p _ _ (parameter_no_global_writes p profile initial larger extension e thread)
    (shared.trans (copies.trans tile))

include pre complete constraints
/-- All actual global stores occur after the original full K loop. This
retains the original loop's real shared writes and collective events. -/
theorem active_output_entry_no_global_writes (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    NoGlobalWrites p (runNative p profile thread larger (e.execution.oracle thread) (77+15*(p.k.toNat/16))) := by
  obtain ⟨entry,runEntry,pcEntry,statusEntry,regsEntry,_⟩:=
    actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  have none : NoGlobalWrites p entry:=by
    rw [←runEntry]
    exact active_entry_no_global_writes p profile initial larger extension e thread active
  have allActive : ∀ earlier,earlier<p.k.toNat/16 → loopInactive (counterAt 0 earlier) (launchReadParams p).k=false:=by
    intro earlier bound;exact loop_active_before_tiles p.k earlier bound
  obtain ⟨last,accumulator,runLast,pc,status,regs,_⟩:=actual_active_history p larger extension profile thread
    (e.execution.oracle thread) (e.execution.steps thread) 75 (complete thread) (launchReadParams p) _ _ 0
    (fun _=>0) entry runEntry pcEntry statusEntry regsEntry (p.k.toNat/16) allActive
  have inherited:=history_global_writes_inherited p profile initial a b pre larger extension e complete w constraints
    thread 75 (launchReadParams p) _ _ 0 (fun _=>0) entry runEntry pcEntry statusEntry regsEntry (p.k.toNat/16) allActive
  rw [runLast] at inherited
  have lastNone:=no_global_writes_of_inherited p entry last none inherited
  have runGuard:=loop_guard_at_visit p larger profile thread (e.execution.oracle thread) (75+15*(p.k.toNat/16))
    (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16)) accumulator last regs runLast pc status
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  exact no_global_writes_of_events_eq p _ _ lastNone
    (loop_guard_control last (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1

end SourceWrites
#print axioms iteration_global_writes_inherited
#print axioms history_global_writes_inherited
#print axioms active_output_entry_no_global_writes
end AmpereTiledMatmul.NativeFrame
