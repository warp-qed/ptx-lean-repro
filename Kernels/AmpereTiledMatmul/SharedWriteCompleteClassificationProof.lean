import Kernels.AmpereTiledMatmul.SharedWritePrefixProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def SharedWritesIn (p : Params) (thread : ThreadCoord (geometry p))
    (index count : Nat) (s : MachineState) : Prop :=
  ∀ event operation access,event∈s.events → event.memory?=some operation →
    operation.write=some access → access.footprint.space=.shared ((geometry p).threadId thread).cta →
    ∃ slice,slice<count ∧
      (SharedCopyWriteAt p thread false (index+15*slice+3) event access ∨
       SharedCopyWriteAt p thread true (index+15*slice+4) event access)

theorem shared_writes_in_of_events_eq (p : Params) (thread : ThreadCoord (geometry p))
    (index count : Nat) (before after : MachineState)
    (covered : SharedWritesIn p thread index count before) (events : after.events=before.events) :
    SharedWritesIn p thread index count after := by
  intro event operation access member memory written shared
  rw [events] at member
  exact covered event operation access member memory written shared

theorem shared_writes_in_exit (p : Params) (thread : ThreadCoord (geometry p))
    (index count : Nat) (s : MachineState) (covered : SharedWritesIn p thread index count s) :
    SharedWritesIn p thread index count (exitResult p thread s) := by
  intro event operation access member memory written shared
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact covered event operation access old memory written shared
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory

theorem shared_writes_in_store (p : Params) (thread : ThreadCoord (geometry p))
    (index count : Nat) (s : MachineState) (write : MemoryAccess SymbolicByte)
    (global : write.footprint.space=.global p.launch.device)
    (covered : SharedWritesIn p thread index count s) :
    SharedWritesIn p thread index count ((s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some write⟩).advance) := by
  intro event operation access member memory written shared
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact covered event operation access old memory written shared
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory;cases written;rw [global] at shared;cases shared

theorem consistent_active_full_loop_shared_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    SharedWritesIn p thread 75 (p.k.toNat/16)
      (runState p profile thread (e.execution.oracle thread) (75+15*(p.k.toNat/16))) := by
  obtain ⟨s,runStart,pcStart,statusStart,regsStart⟩:=
    consistent_active_loop_entry p profile initial a b pre e consistent complete thread active
  have none:=consistent_active_entry_no_shared_writes p profile initial a b pre e consistent complete thread active
  rw [runStart] at none
  intro event operation access member memory written shared
  have classified:=actual_history_write_classification p profile initial e consistent.1 complete w constraints thread
    75 (launchReadParams p) _ _ 0 (fun _=>0) s runStart pcStart statusStart regsStart (p.k.toNat/16)
    (by intro earlier bound;exact loop_active_before_tiles p.k earlier bound)
    event operation access member memory written
  rcases classified with old | classified
  · exact False.elim (none event operation access old memory written shared)
  · exact classified

theorem consistent_active_output_entry_shared_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    SharedWritesIn p thread 75 (p.k.toNat/16) (runState p profile thread (e.execution.oracle thread) (77+15*(p.k.toNat/16))) := by
  obtain ⟨next,last,runNext,pc,status,regs,_,_⟩:=
    consistent_active_full_k_history p profile initial a b pre e consistent complete w constraints thread active
  have records:=consistent_active_full_loop_shared_writes p profile initial a b pre e consistent complete w constraints thread active
  rw [runNext] at records
  have runGuard:=loop_guard_at_visit p profile thread (e.execution.oracle thread)
    (75+15*(p.k.toNat/16)) (launchReadParams p) _ _ (counterAt 0 (p.k.toNat/16))
    last next regs runNext pc status
  have time : 75+15*(p.k.toNat/16)+2=77+15*(p.k.toNat/16):=by omega
  rw [time] at runGuard
  rw [runGuard]
  change SharedWritesIn p thread 75 (p.k.toNat/16) (loopGuarded next (counterAt 0 (p.k.toNat/16)) p.k)
  exact shared_writes_in_of_events_eq p thread 75 (p.k.toNat/16) _ _ records
    (loop_guard_control next (counterAt 0 (p.k.toNat/16)) p.k).2.2.2.1

theorem consistent_active_store_entry_shared_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    SharedWritesIn p thread 75 (p.k.toNat/16) (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16))) := by
  obtain ⟨entry,last,runEntry,pc,status,outputRegs,_,_⟩:=
    consistent_active_output_entry p profile initial a b pre e consistent complete w constraints thread active
  have records:=consistent_active_output_entry_shared_writes p profile initial a b pre e consistent complete w constraints thread active
  rw [runEntry] at records
  have run:=actual_output_addresses p profile thread (e.execution.oracle thread)
    (77+15*(p.k.toNat/16)) p.n p.c entry outputRegs runEntry pc status 14 (by decide)
  have time : 77+15*(p.k.toNat/16)+14=91+15*(p.k.toNat/16):=by omega
  rw [time] at run
  rw [run]
  exact shared_writes_in_of_events_eq p thread 75 (p.k.toNat/16) _ _ records
    (output_address_frame p thread p.n p.c entry 14 (by decide)).2.2.2.2

theorem consistent_active_store_prefix_shared_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ count,count≤4 → SharedWritesIn p thread 75 (p.k.toNat/16)
      (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)) := by
  intro count bound
  induction count with
  | zero=>
    rw [Nat.add_zero]
    exact consistent_active_store_entry_shared_writes p profile initial a b pre e consistent complete w constraints thread active
  | succ count ih=>
    have old:=ih (by omega)
    let i : Fin 4:=⟨count,by omega⟩
    obtain ⟨last,_,_,data,_⟩:=
      consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
    obtain ⟨access,made,nextEq⟩:=data i
    have global:=made_global_read_space p thread (outputStoreAddress p thread i)
      (outputStorePayload last i) 4 access made
    have time : 91+15*(p.k.toNat/16)+(count+1)=91+15*(p.k.toNat/16)+i.val+1:=by rfl
    rw [time,nextEq]
    exact shared_writes_in_store p thread 75 (p.k.toNat/16) _ access global old

theorem consistent_active_complete_shared_writes (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    SharedWritesIn p thread 75 (p.k.toNat/16) (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  obtain ⟨_,_,final,_,_⟩:=
    consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  have stores:=consistent_active_store_prefix_shared_writes p profile initial a b pre e consistent complete w constraints thread active 4 (by decide)
  have time : 91+15*(p.k.toNat/16)+4=95+15*(p.k.toNat/16):=by omega
  rw [time] at stores
  rw [final]
  exact shared_writes_in_exit p thread 75 (p.k.toNat/16) _ stores


#print axioms consistent_active_complete_shared_writes
end AmpereTiledMatmul.Verification
