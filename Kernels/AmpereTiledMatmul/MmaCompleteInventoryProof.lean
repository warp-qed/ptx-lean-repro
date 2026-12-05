import Kernels.AmpereTiledMatmul.MmaPrefixInventoryProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def MmaPointsIn (p : Params) (thread : ThreadCoord (geometry p))
    (index count : Nat) (s : MachineState) : Prop :=
  ∀ event point record,event∈s.events → event.origin=.program point → event.kind=.mma16816 record →
    ∃ slice,slice<count ∧ point=⟨(geometry p).threadId thread,index+15*slice+10,0,0⟩

theorem mma_points_events_eq (p : Params) (thread : ThreadCoord (geometry p))
    (index count : Nat) (before after : MachineState)
    (old : MmaPointsIn p thread index count before) (events : after.events=before.events) :
    MmaPointsIn p thread index count after := by
  intro event point record member origin kind
  rw [events] at member
  exact old event point record member origin kind

theorem mma_points_exit (p : Params) (thread : ThreadCoord (geometry p))
    (index count : Nat) (s : MachineState) (old : MmaPointsIn p thread index count s) :
    MmaPointsIn p thread index count (exitResult p thread s) := by
  intro event point record member origin kind
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with member | fresh
  · exact old event point record member origin kind
  · simp only [List.mem_singleton] at fresh
    subst event;cases kind

theorem mma_points_store (p : Params) (thread : ThreadCoord (geometry p))
    (index count : Nat) (s : MachineState) (write : MemoryAccess SymbolicByte)
    (old : MmaPointsIn p thread index count s) :
    MmaPointsIn p thread index count ((s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩).advance) := by
  intro event point record member origin kind
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with member | fresh
  · exact old event point record member origin kind
  · simp only [List.mem_singleton] at fresh
    subst event;cases kind

theorem consistent_active_full_loop_mma_points (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    MmaPointsIn p thread 75 (p.k.toNat/16)
      (runState p profile thread (e.execution.oracle thread) (75+15*(p.k.toNat/16))) := by
  have each (count : Nat) : count≤p.k.toNat/16 →
      MmaPointsIn p thread 75 count (runState p profile thread (e.execution.oracle thread) (75+15*count)):=by
    induction count with
    | zero=>
      intro _ event point record member origin kind
      have none:=consistent_active_entry_no_mma p profile initial a b pre e consistent complete thread active
      simp only [Nat.mul_zero,Nat.add_zero] at member
      exact False.elim (none event record member kind)
    | succ count ih=>
      intro bound event point record member origin kind
      have classified:=consistent_actual_slice_new_mma p profile initial a b pre e consistent complete w constraints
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
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    MmaPointsIn p thread 75 (p.k.toNat/16) (runState p profile thread (e.execution.oracle thread) (77+15*(p.k.toNat/16))) := by
  obtain ⟨next,last,runNext,pc,status,regs,_,_⟩:=
    consistent_active_full_k_history p profile initial a b pre e consistent complete w constraints thread active
  have records:=consistent_active_full_loop_mma_points p profile initial a b pre e consistent complete w constraints thread active
  rw [runNext] at records
  have runGuard:=loop_guard_at_visit p profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regs runNext pc status
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  change MmaPointsIn p thread 75 (p.k.toNat/16) (loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k)
  exact mma_points_events_eq p thread 75 (p.k.toNat/16) _ _ records
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1

theorem consistent_active_store_entry_mma_points (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    MmaPointsIn p thread 75 (p.k.toNat/16) (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16))) := by
  obtain ⟨entry,last,runEntry,pc,status,outputRegs,_,_⟩:=
    consistent_active_output_entry p profile initial a b pre e consistent complete w constraints thread active
  have records:=consistent_active_output_entry_mma_points p profile initial a b pre e consistent complete w constraints thread active
  rw [runEntry] at records
  have run:=actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c entry outputRegs runEntry pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  rw [run]
  exact mma_points_events_eq p thread 75 (p.k.toNat/16) _ _ records
    (output_address_frame p thread p.n p.c entry 14 (by decide)).2.2.2.2

theorem consistent_active_store_prefix_mma_points (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ count,count≤4 → MmaPointsIn p thread 75 (p.k.toNat/16)
      (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)) := by
  intro count bound
  induction count with
  | zero=>
    rw [Nat.add_zero]
    exact consistent_active_store_entry_mma_points p profile initial a b pre e consistent complete w constraints thread active
  | succ count ih=>
    have old:=ih (by omega)
    let i : Fin 4:=⟨count,by omega⟩
    obtain ⟨access,nextEq,_⟩:=
      consistent_actual_output_allocations p profile initial a b pre e consistent complete w constraints thread active i
    have time : 91+15*(p.k.toNat/16)+(count+1)=91+15*(p.k.toNat/16)+i.val+1:=by rfl
    rw [time,nextEq]
    exact mma_points_store p thread 75 (p.k.toNat/16) _ access old

theorem consistent_active_complete_mma_points (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    MmaPointsIn p thread 75 (p.k.toNat/16) (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  obtain ⟨_,_,final,_,_⟩:=
    consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  have stores:=consistent_active_store_prefix_mma_points p profile initial a b pre e consistent complete w constraints thread active 4 (by decide)
  have time : 91+15*(p.k.toNat/16)+4=95+15*(p.k.toNat/16):=by omega
  rw [time] at stores
  rw [final]
  exact mma_points_exit p thread 75 (p.k.toNat/16) _ stores


#print axioms consistent_active_complete_mma_points
end AmpereTiledMatmul.Verification
