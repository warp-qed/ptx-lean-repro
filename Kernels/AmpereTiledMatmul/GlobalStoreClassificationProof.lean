import Kernels.AmpereTiledMatmul.OutputStoreClockProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

def GlobalStoreAt (p : Params) (thread : ThreadCoord (geometry p)) (i : Fin 4)
    (event : Event SymbolicByte) (access : MemoryAccess SymbolicByte) : Prop :=
  event.origin=.program ⟨(geometry p).threadId thread,92+15*(p.k.toNat/16)+i.val,0,0⟩ ∧
  event.kind=.memory ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩ ∧
  access.footprint.size=4 ∧ access.footprint.base.toNat%4=0

def GlobalStoreEvents (p : Params) (thread : ThreadCoord (geometry p)) (s : MachineState) : Prop :=
  ∀ event operation access,event∈s.events → event.memory?=some operation →
    operation.write=some access → access.footprint.space=.global p.launch.device →
    ∃ i,GlobalStoreAt p thread i event access

theorem global_store_events_of_none (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (none : NoGlobalWrites p s) : GlobalStoreEvents p thread s := by
  intro event operation access member memory written global
  exact False.elim (none event operation access member memory written global)

theorem global_store_events_step (p : Params) (thread : ThreadCoord (geometry p)) (s next : MachineState)
    (access : MemoryAccess SymbolicByte) (old : GlobalStoreEvents p thread s) (i : Fin 4)
    (clock : s.instruction=92+15*(p.k.toNat/16)+i.val)
    (nextEq : next=(s.emitMemory (geometry p) thread
      ⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩).advance)
    (width : access.footprint.size=4) (aligned : access.footprint.base.toNat%4=0) :
    GlobalStoreEvents p thread next := by
  intro event operation written member memory writing global
  rw [nextEq] at member
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with earlier | fresh
  · exact old event operation written earlier memory writing global
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory;cases writing
    refine ⟨i,?_,rfl,width,aligned⟩
    rw [clock]

theorem global_store_events_exit (p : Params) (thread : ThreadCoord (geometry p))
    (s : MachineState) (old : GlobalStoreEvents p thread s) :
    GlobalStoreEvents p thread (exitResult p thread s) := by
  intro event operation access member memory written global
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with earlier | fresh
  · exact old event operation access earlier memory written global
  · simp only [List.mem_singleton] at fresh
    subst event;cases memory

theorem consistent_active_global_store_prefix_events (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    ∀ count,count≤4 → GlobalStoreEvents p thread
      (runState p profile thread (e.execution.oracle thread) (91+15*(p.k.toNat/16)+count)) := by
  intro count bound
  induction count with
  | zero=>
    rw [Nat.add_zero]
    exact global_store_events_of_none p thread _
      (consistent_active_store_entry_no_global_writes p profile initial a b pre e consistent complete w constraints thread active)
  | succ count ih=>
    have old:=ih (by omega)
    let i : Fin 4:=⟨count,by omega⟩
    obtain ⟨last,_,_,data,_⟩:=consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
    obtain ⟨access,made,nextEq⟩:=data i
    obtain ⟨address,_,_,base,width,_,_,_,addressAligned,_⟩:=MachineState.makeMemoryAccess_sound
      (memory p) ((geometry p).threadId thread) .global (outputStoreAddress p thread i)
      (outputStorePayload last i) 4 access made
    have size : access.footprint.size=4:=width
    have alignment : access.footprint.base.toNat%4=0:=by rw [base];exact addressAligned
    have clock:=(consistent_output_store_prefix_clock p profile initial a b pre e consistent complete w constraints thread active
      count (by omega)).2
    exact global_store_events_step p thread _ _ access old i clock nextEq size alignment

theorem consistent_active_complete_global_store_events (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (active : tileInactive p thread p.m p.n=false) :
    GlobalStoreEvents p thread (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  obtain ⟨_,_,final,_,_⟩:=consistent_active_complete_output_trace p profile initial a b pre e consistent complete w constraints thread active
  have stores:=consistent_active_global_store_prefix_events p profile initial a b pre e consistent complete w constraints thread active 4 (by decide)
  have time : 91+15*(p.k.toNat/16)+4=95+15*(p.k.toNat/16):=by omega
  rw [time] at stores
  rw [final]
  exact global_store_events_exit p thread _ stores

theorem consistent_complete_global_store_events (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) :
    GlobalStoreEvents p thread (runState p profile thread (e.execution.oracle thread) (e.execution.steps thread)) := by
  cases active : tileInactive p thread p.m p.n with
  | false=>exact consistent_active_complete_global_store_events p profile initial a b pre e consistent complete w constraints thread active
  | true=>
    exact global_store_events_of_none p thread _
      (consistent_inactive_no_global_writes p profile initial a b pre e consistent complete thread active)

theorem graph_global_store_classification (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (e : ObservedExecution (kernel p profile initial))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (actual : (w.graph e).memory? id=some operation)
    (written : operation.write=some access) (global : access.footprint.space=.global p.launch.device) :
    ∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte) (i : Fin 4),
      tileInactive p thread p.m p.n=false ∧ (w.graph e).event? id=some event ∧ GlobalStoreAt p thread i event access := by
  rcases graph_memory_cases p profile initial e w.rf w.co w.sc id operation actual with
    ⟨thread,event,member,here,memory⟩ | ⟨site,_,observer,_⟩
  · obtain ⟨i,classed⟩:=consistent_complete_global_store_events p profile initial a b pre e consistent complete w constraints
      thread event operation access member memory written global
    have active : tileInactive p thread p.m p.n=false:=by
      cases h : tileInactive p thread p.m p.n with
      | false=>rfl
      | true=>
        exact False.elim (consistent_inactive_no_global_writes p profile initial a b pre e consistent complete thread h
          event operation access member memory written global)
    exact ⟨thread,event,i,active,here,classed⟩
  · rw [observer] at written;cases written

#print axioms graph_global_store_classification
end AmpereTiledMatmul.Verification
