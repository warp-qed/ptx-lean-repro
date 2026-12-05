import Kernels.AmpereTiledMatmul.GlobalWriteLoopProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem consistent_active_output_entry_no_global_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    NoGlobalWrites p (runState p profile thread (e.execution.oracle thread) (77+15*(p.k.toNat/16))) := by
  obtain ⟨s,runStart,pcStart,statusStart,regsStart⟩:=
    consistent_active_loop_entry p profile initial a b pre e consistent complete thread active
  have startNone : NoGlobalWrites p s:=by
    rw [←runStart]
    exact consistent_active_entry_no_global_writes p profile initial a b pre e consistent complete thread active
  have allActive : ∀ earlier,earlier<p.k.toNat/16 →
      loopInactive (counterAt 0 earlier) (launchReadParams p).k=false:=by
    intro earlier before
    exact loop_active_before_tiles p.k earlier before
  obtain ⟨next,last,runNext,pcNext,statusNext,regsNext,_⟩:=
    actual_active_history p profile initial e consistent.1 complete w constraints thread 75
      (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart (p.k.toNat/16) allActive
  have history:=actual_history_global_writes_inherited p profile initial e consistent.1 complete w constraints
    thread 75 (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart (p.k.toNat/16) allActive
  rw [runNext] at history
  have nextNone:=no_global_writes_of_inherited p s next startNone history
  have runGuard:=loop_guard_at_visit p profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regsNext runNext pcNext statusNext
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  exact no_global_writes_of_events_eq p _ _ nextNone
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1

theorem consistent_active_store_entry_no_global_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    NoGlobalWrites p (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16))) := by
  obtain ⟨entry,last,runEntry,pc,status,outputRegs,_,_⟩:=
    consistent_active_output_entry p profile initial a b pre e consistent complete w constraints thread active
  have none:=consistent_active_output_entry_no_global_writes p profile initial a b pre e consistent complete w constraints thread active
  rw [runEntry] at none
  have run:=actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c entry outputRegs runEntry pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  rw [run]
  exact no_global_writes_of_events_eq p _ _ none
    (output_address_frame p thread p.n p.c entry 14 (by decide)).2.2.2.2

/-- A property of all actual global write events, including their resolved
physical storage. No equality to the intended matrix product is used. -/
def GlobalWritesOnlyC (p : Params) (s : MachineState) : Prop :=
  ∀ event operation access physical value,event∈s.events → event.memory?=some operation →
    operation.write=some access → access.footprint.space=.global p.launch.device →
    access.atPhysical (memory p).layout physical value → physical.allocation=2

theorem global_writes_only_C_of_none (p : Params) (s : MachineState) (none : NoGlobalWrites p s) :
    GlobalWritesOnlyC p s := by
  intro event operation access physical value member memory write global actual
  exact False.elim (none event operation access member memory write global)

theorem global_store_only_C (p : Params) (thread : ThreadCoord (geometry p)) (before next : MachineState)
    (access : MemoryAccess SymbolicByte) (old : GlobalWritesOnlyC p before)
    (nextEq : next=(before.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance)
    (allocation : ∀ physical value,access.atPhysical (memory p).layout physical value → physical.allocation=2) :
    GlobalWritesOnlyC p next := by
  intro event operation written physical value member memory write global actual
  rw [nextEq] at member
  change event∈before.events++[_] at member
  rcases List.mem_append.mp member with earlier | fresh
  · exact old event operation written physical value earlier memory write global actual
  · simp only [List.mem_singleton] at fresh
    subst event
    cases memory
    cases write
    exact allocation physical value actual

theorem exit_global_writes_only_C (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (old : GlobalWritesOnlyC p s) : GlobalWritesOnlyC p (exitResult p thread s) := by
  intro event operation written physical value member memory write global actual
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with earlier | fresh
  · exact old event operation written physical value earlier memory write global actual
  · simp only [List.mem_singleton] at fresh
    subst event
    cases memory

theorem consistent_active_store_prefix_only_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ count,count≤4 → GlobalWritesOnlyC p
      (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)) := by
  intro count bound
  induction count with
  | zero=>
    rw [Nat.add_zero]
    exact global_writes_only_C_of_none p _
      (consistent_active_store_entry_no_global_writes p profile initial a b pre e consistent complete w constraints thread active)
  | succ count ih=>
    have old:=ih (by omega)
    let i : Fin 4:=⟨count,by omega⟩
    obtain ⟨access,nextEq,allocation⟩:=
      consistent_actual_output_allocations p profile initial a b pre e consistent complete w constraints thread active i
    have next:=global_store_only_C p thread _ _ access old nextEq allocation
    exact next

theorem consistent_active_complete_global_writes_only_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    GlobalWritesOnlyC p (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  obtain ⟨_,_,final,_,_⟩:=
    consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  have stores:=consistent_active_store_prefix_only_C p profile initial a b pre e consistent complete w constraints thread active 4 (by decide)
  have time : 91+15*(p.k.toNat/16)+4=95+15*(p.k.toNat/16):=by omega
  rw [time] at stores
  rw [final]
  exact exit_global_writes_only_C p thread _ stores

/-- Covers inactive threads as well as complete full-K active threads. -/
theorem consistent_complete_global_writes_only_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    GlobalWritesOnlyC p (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  cases active : tileInactive p thread p.m p.n with
  | false=>exact consistent_active_complete_global_writes_only_C p profile initial a b pre e consistent complete w constraints thread active
  | true=>
    exact global_writes_only_C_of_none p _
      (consistent_inactive_no_global_writes p profile initial a b pre e consistent complete thread active)

#print axioms consistent_active_store_entry_no_global_writes
#print axioms consistent_active_store_prefix_only_C
#print axioms consistent_complete_global_writes_only_C
end AmpereTiledMatmul.Verification
