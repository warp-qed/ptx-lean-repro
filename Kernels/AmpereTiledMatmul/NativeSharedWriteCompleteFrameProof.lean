import Kernels.AmpereTiledMatmul.NativeSharedWriteHistoryFrameProof
import Kernels.AmpereTiledMatmul.NativeGraphGlobalWriteSourceProof
import Kernels.AmpereTiledMatmul.SharedWriteCompleteClassificationProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
include pre extension complete constraints

theorem parameter_no_shared_writes (thread : ThreadCoord (geometry p)) :
    NoSharedWrites p thread (runNative p profile thread larger (e.execution.oracle thread) 6) := by
  rw [actual_parameter_prefix p larger extension profile thread (e.execution.oracle thread) 6 (by decide)]
  exact parameter_prefix_no_shared_writes p thread (parameterArguments p) 6 (by decide)

theorem active_entry_no_shared_writes (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    NoSharedWrites p thread (runNative p profile thread larger (e.execution.oracle thread) 75) := by
  rw [actual_active_entry_normal_form p larger extension profile thread (e.execution.oracle thread) active]
  let s6:=runNative p profile thread larger (e.execution.oracle thread) 6
  have shared:=(shared_init_prefix_frame p thread p.m p.n p.k p.a p.b s6 29 (by decide)).2.2.2.2
  have copies:=(copy_pointer_prefix_frame p thread p.m p.n p.k p.a p.b s6 20 (by decide)).2.2.2.2
  have tile:=(tile_address_prefix_frame p thread p.m p.n p.k s6 6 (by decide)).2.2.2.2
  exact no_shared_writes_of_events_eq p thread _ _
    (parameter_no_shared_writes p profile initial a b pre larger extension e complete w constraints thread)
    (shared.trans (copies.trans tile))

/-- All real loop writes retain their exact source slice without importing
an old consistency proof or preselecting matrix/copy values. -/
theorem active_loop_shared_writes (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    SharedWritesIn p thread 75 (p.k.toNat/16)
      (runNative p profile thread larger (e.execution.oracle thread) (75+15*(p.k.toNat/16))) := by
  obtain ⟨s,runStart,pc,status,regs,_⟩:=actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  have none:=active_entry_no_shared_writes p profile initial a b pre larger extension e complete w constraints thread active
  rw [runStart] at none
  intro event operation access member memory written shared
  have classified:=history_write_classification p profile initial a b pre larger extension e complete w constraints
    thread 75 (launchReadParams p) _ _ 0 (fun _=>0) s runStart pc status regs (p.k.toNat/16)
    (by intro earlier bound;exact loop_active_before_tiles p.k earlier bound)
    event operation access member memory written
  rcases classified with old | classified
  · exact False.elim (none event operation access old memory written shared)
  · exact classified

theorem active_output_entry_shared_writes (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    SharedWritesIn p thread 75 (p.k.toNat/16)
      (runNative p profile thread larger (e.execution.oracle thread) (77+15*(p.k.toNat/16))) := by
  obtain ⟨s,runStart,pc,status,regs,_⟩:=actual_active_entry p larger extension profile thread (e.execution.oracle thread) active
  obtain ⟨next,last,runNext,pcNext,statusNext,regsNext,_⟩:=actual_active_history p larger extension profile
    thread (e.execution.oracle thread) (e.execution.steps thread) 75 (complete thread)
    (launchReadParams p) _ _ 0 (fun _=>0) s runStart pc status regs (p.k.toNat/16)
    (by intro earlier bound;exact loop_active_before_tiles p.k earlier bound)
  have records:=active_loop_shared_writes p profile initial a b pre larger extension e complete w constraints thread active
  rw [runNext] at records
  have runGuard:=loop_guard_at_visit p larger profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regsNext runNext pcNext statusNext
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  exact shared_writes_in_of_events_eq p thread 75 (p.k.toNat/16) _ _ records
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1

theorem active_store_entry_shared_writes (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    SharedWritesIn p thread 75 (p.k.toNat/16)
      (runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16))) := by
  obtain ⟨output,last,runOutput,pc,status,outputRegs,_⟩:=actual_active_output_entry p profile larger extension
    initial a b pre e complete thread active
  have records:=active_output_entry_shared_writes p profile initial a b pre larger extension e complete w constraints thread active
  rw [runOutput] at records
  have oldOutput:=(completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (77+15*(p.k.toNat/16))).trans runOutput
  have run:=AmpereTiledMatmul.actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c output outputRegs oldOutput pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  rw [←completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (91+15*(p.k.toNat/16)),run]
  exact shared_writes_in_of_events_eq p thread 75 (p.k.toNat/16) _ _ records
    (output_address_frame p thread p.n p.c output 14 (by decide)).2.2.2.2

/-- The complete actual thread has no shared writes outside its real loop
copy slices. Output stores and ret are checked, including K=0. -/
theorem active_complete_shared_writes (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) :
    SharedWritesIn p thread 75 (p.k.toNat/16) (e.execution.finalState thread) := by
  let c : Witness.ActiveInput p:=⟨initial,a,b,pre,thread,active⟩
  obtain ⟨entry,last,none,runs,final⟩:=actual_output_source_trace p c profile larger extension e complete w constraints
  have records:=active_store_entry_shared_writes p profile initial a b pre larger extension e complete w constraints thread active
  have runEntry : runNative p profile thread larger (e.execution.oracle thread) (91+15*(p.k.toNat/16))=entry:=by
    simpa only [Nat.add_zero,Witness.stores] using runs 0 (by decide)
  rw [runEntry] at records
  intro event operation access member memory written shared
  rw [final] at member
  change event∈(Witness.stores p c last entry 4).events++[_] at member
  rcases List.mem_append.mp member with stores | exit
  · rcases stored_event_cases p c last entry 4 (by decide) event stores with old | ⟨j,_,same⟩
    · exact records event operation access old memory written shared
    · subst event
      cases memory
      cases written
      rw [(Witness.output_access_valid p c last j).2] at shared
      cases shared
  · simp only [List.mem_singleton] at exit
    subst event;cases memory

end
#print axioms active_loop_shared_writes
#print axioms active_complete_shared_writes
end AmpereTiledMatmul.NativeFrame
