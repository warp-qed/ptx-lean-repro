import Kernels.AmpereTiledMatmul.NonCReadSliceProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem reads_outside_C_store (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (write : MemoryAccess SymbolicByte) (old : ReadsOutsideC p s) :
    ReadsOutsideC p ((s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩).advance) := by
  intro event operation access physical value member memory reading actual
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with earlier | fresh
  · exact old event operation access physical value earlier memory reading actual
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory;cases reading

theorem consistent_active_full_loop_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (75+15*(p.k.toNat/16))) := by
  have each (count : Nat) : count≤p.k.toNat/16 →
      ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (75+15*count)):=by
    induction count with
    | zero=>
      intro _
      simpa only [Nat.mul_zero,Nat.add_zero] using
        consistent_active_entry_reads_outside_C p profile initial a b pre e consistent complete thread active
    | succ count ih=>
      intro bound
      exact actual_slice_reads_outside_C p profile initial a b pre e consistent complete w constraints
        thread active count (by omega) (ih (by omega))
  exact each _ (by rfl)

theorem consistent_active_output_entry_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (77+15*(p.k.toNat/16))) := by
  obtain ⟨next,last,runNext,pc,status,regs,_,_⟩:=
    consistent_active_full_k_history p profile initial a b pre e consistent complete w constraints thread active
  have records:=consistent_active_full_loop_reads_outside_C p profile initial a b pre e consistent complete w constraints thread active
  rw [runNext] at records
  have runGuard:=loop_guard_at_visit p profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regs runNext pc status
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  change ReadsOutsideC p (loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k)
  exact reads_outside_C_of_events_eq p _ _ records
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1

theorem consistent_active_store_entry_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16))) := by
  obtain ⟨entry,last,runEntry,pc,status,outputRegs,_,_⟩:=
    consistent_active_output_entry p profile initial a b pre e consistent complete w constraints thread active
  have records:=consistent_active_output_entry_reads_outside_C p profile initial a b pre e consistent complete w constraints thread active
  rw [runEntry] at records
  have run:=actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c entry outputRegs runEntry pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  rw [run]
  exact reads_outside_C_of_events_eq p _ _ records
    (output_address_frame p thread p.n p.c entry 14 (by decide)).2.2.2.2

theorem consistent_active_store_prefix_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ count,count≤4 → ReadsOutsideC p
      (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)) := by
  intro count bound
  induction count with
  | zero=>
    rw [Nat.add_zero]
    exact consistent_active_store_entry_reads_outside_C p profile initial a b pre e consistent complete w constraints thread active
  | succ count ih=>
    have old:=ih (by omega)
    let i : Fin 4:=⟨count,by omega⟩
    obtain ⟨access,nextEq,_⟩:=
      consistent_actual_output_allocations p profile initial a b pre e consistent complete w constraints thread active i
    have time : 91+15*(p.k.toNat/16)+(count+1)=91+15*(p.k.toNat/16)+i.val+1:=by rfl
    rw [time,nextEq]
    exact reads_outside_C_store p thread _ access old

theorem consistent_active_complete_reads_outside_C (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ReadsOutsideC p (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  obtain ⟨_,_,final,_,_⟩:=
    consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  have stores:=consistent_active_store_prefix_reads_outside_C p profile initial a b pre e consistent complete w constraints thread active 4 (by decide)
  have time : 91+15*(p.k.toNat/16)+4=95+15*(p.k.toNat/16):=by omega
  rw [time] at stores
  rw [final]
  exact exit_result_reads_outside_C p thread _ stores


#print axioms consistent_active_complete_reads_outside_C
end AmpereTiledMatmul.Verification
