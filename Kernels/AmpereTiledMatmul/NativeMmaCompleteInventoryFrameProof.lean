import Kernels.AmpereTiledMatmul.NativeMmaPrefixInventoryFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_active_full_loop_mma_points (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    MmaPointsIn p thread 75 (p.k.toNat/16)
      (runNative p profile thread larger (e.execution.oracle thread) (75+15*(p.k.toNat/16))) := by
  have each (count : Nat) : count≤p.k.toNat/16 →
      MmaPointsIn p thread 75 count (runNative p profile thread larger (e.execution.oracle thread) (75+15*count)):=by
    induction count with
    | zero=>
      intro _ event point record member origin kind
      have none:=consistent_active_entry_no_mma p profile initial a b pre larger extension e complete w constraints thread active
      simp only [Nat.mul_zero,Nat.add_zero] at member
      exact False.elim (none event record member kind)
    | succ count ih=>
      intro bound event point record member origin kind
      have classified:=consistent_actual_slice_new_mma p profile initial a b pre larger extension e complete w constraints
        thread active count (by omega) event point record member origin kind
      rcases classified with old | fresh
      · obtain ⟨slice,earlier,pointEq⟩:=ih (by omega) event point record old origin kind
        exact ⟨slice,by omega,pointEq⟩
      · refine ⟨count,by omega,?_⟩
        have clock : 85+15*count=75+15*count+10:=by omega
        simpa only [clock] using fresh
  exact each _ (Nat.le_refl _)

theorem consistent_active_output_entry_mma_points (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    MmaPointsIn p thread 75 (p.k.toNat/16) (runNative p profile thread larger (e.execution.oracle thread) (77+15*(p.k.toNat/16))) := by
  obtain ⟨entry,runEntry,entryPC,entryStatus,entryRegs,_⟩:=
    actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  obtain ⟨next,last,runNext,pc,status,regs,_⟩:=
    actual_active_history p larger extension profile thread (e.execution.oracle thread)
      (e.execution.steps thread) 75 (complete thread) (launchReadParams p) _ _ 0 (fun _=>0)
      entry runEntry entryPC entryStatus entryRegs (p.k.toNat/16)
      (by intro earlier bound;exact loop_active_before_tiles p.k earlier bound)
  have records:=consistent_active_full_loop_mma_points p profile initial a b pre larger extension e complete w constraints thread active
  rw [runNext] at records
  have runGuard:=loop_guard_at_visit p larger profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regs runNext pc status
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  change MmaPointsIn p thread 75 (p.k.toNat/16) (loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k)
  exact mma_points_events_eq p thread 75 (p.k.toNat/16) _ _ records
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1


section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

theorem consistent_active_store_entry_mma_points (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    MmaPointsIn p thread 75 (p.k.toNat/16)
      (runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16))) := by
  obtain ⟨output,last,runOutput,pc,status,outputRegs,_⟩:=actual_active_output_entry p profile larger extension
    initial a b pre e complete thread active
  have records:=consistent_active_output_entry_mma_points p profile initial a b pre larger extension e complete w constraints thread active
  rw [runOutput] at records
  have oldOutput:=(completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (77+15*(p.k.toNat/16))).trans runOutput
  have run:=AmpereTiledMatmul.actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c output outputRegs oldOutput pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  rw [←completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (91+15*(p.k.toNat/16)),run]
  exact mma_points_events_eq p thread 75 (p.k.toNat/16) _ _ records
    (output_address_frame p thread p.n p.c output 14 (by decide)).2.2.2.2

/-- The complete actual thread has no shared reads outside its real loop
matrix-load slices. Output stores and ret are checked, including K=0. -/
theorem consistent_active_complete_mma_points (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    MmaPointsIn p thread 75 (p.k.toNat/16) (e.execution.finalState thread) := by
  let c : Witness.ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  obtain ⟨entry,last,none,runs,final⟩:=actual_output_source_trace p c profile larger extension e complete w constraints
  have records:=consistent_active_store_entry_mma_points p profile initial a b pre larger extension e complete w constraints thread active
  have runEntry : runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16))=entry:=by
    simpa only [Nat.add_zero,Witness.stores] using runs 0 (by decide)
  rw [runEntry] at records
  intro event point record member origin kind
  rw [final] at member
  change event∈(Witness.stores p c last entry 4).events++[_] at member
  rcases List.mem_append.mp member with stores | exit
  · rcases stored_event_cases p c last entry 4 (by decide) event stores with old | ⟨j,_,same⟩
    · exact records event point record old origin kind
    · subst event
      cases kind
  · simp only [List.mem_singleton] at exit
    subst event;cases kind

end
#print axioms consistent_active_complete_mma_points
end AmpereTiledMatmul.NativeFrame
