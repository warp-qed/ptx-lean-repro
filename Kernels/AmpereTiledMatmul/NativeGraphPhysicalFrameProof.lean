import Kernels.AmpereTiledMatmul.NativeCandidateFrameProof
import Frontend.NativeAllocatedAccessFrameRules
import Common.Proof.Execution.Memory.GraphMemoryEventInvariantRules

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem thread_events_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) (thread : ThreadCoord (geometry p)) :
    (originalCandidate e.execution).threadEvents thread=e.execution.threadEvents thread :=
  congrArg MachineState.events (finalState_eq p profile initial a b pre larger extension e complete w constraints thread)

/-- Actual enlarged program events are well formed and mapped in the
ORIGINAL layout, by their proved whole-state source correspondence. This
does not classify or remove the enlarged domain's synthetic Observer reads. -/
theorem program_memory_ready (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    MachineState.MemoryEventsWellFormedAndMapped (memory p).layout e.execution.events := by
  have original:=(originalCandidate e.execution).events_memory_ready
  rw [program_events_eq p profile initial a b pre larger extension e complete w constraints] at original
  exact original

theorem program_access_physical_iff (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈e.execution.events) (selected : event.memory?=some operation)
    (facet : operation.read=some access ∨ operation.write=some access) (physical : PhysicalByte) (value : SymbolicByte) :
    access.atPhysical (memory p).layout physical value ↔ access.atPhysical larger.layout physical value := by
  have ready:=program_memory_ready p profile initial a b pre larger extension e complete w constraints event operation member selected
  exact extension.allocated_access_physical_iff access (ready.2 access facet) physical value

theorem graph_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (e : ObservedExecution (extendedKernel p profile initial larger))
    (w : ConsistencyWitness) (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (w.graph e).memory? id=some operation) :
    (∃ event,event∈e.execution.events ∧ (w.graph e).event? id=some event ∧ event.memory?=some operation) ∨
    (∃ site∈e.domain.sites,
      operation=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (w.graph e).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  cases here : (w.graph e).event? id with
  | none=>simp [ExecutionGraph.memory?,here] at found
  | some event=>
    have selected : event.memory?=some operation:=by simpa only [ExecutionGraph.memory?,here,Option.bind_some] using found
    have member : event∈e.events:=List.mem_of_getElem? here
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
    rcases member with ((start | raw) | finish) | observer
    · subst event;cases selected
    · exact Or.inl ⟨event,raw,rfl,selected⟩
    · subst event;cases selected
    · obtain ⟨site,inside,same⟩:=List.mem_map.mp observer
      subst event
      exact Or.inr ⟨site,inside,(Option.some.inj selected).symm,rfl⟩

/-- Every write in the FULL enlarged observation graph is an actual original
program access, with its old physical identity and payload. All actual
Observer reads remain in the graph; their no-write property is used here. -/
theorem graph_write_from_original_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (id : Nat) (physical : PhysicalByte) (value : SymbolicByte)
    (written : (w.graph e).toByteGraph.writes id physical value) :
    ∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte)
      (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte),
      event∈(originalCandidate e.execution).threadEvents thread ∧
      (w.graph e).event? id=some event ∧ event.memory?=some operation ∧ operation.write=some access ∧
      access.footprint.allocated (memory p).layout ∧ access.atPhysical (memory p).layout physical value := by
  obtain ⟨operation,found,access,write,actual⟩:=written
  change access.atPhysical larger.layout physical value at actual
  rcases graph_memory_cases p profile initial larger e w id operation found with
    ⟨event,member,here,selected⟩ | ⟨site,inside,observer,_⟩
  · obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp member
    have inOriginal : event∈(originalCandidate e.execution).threadEvents thread:=by
      rw [thread_events_eq p profile initial a b pre larger extension e complete w constraints thread]
      exact inThread
    have ready:=program_memory_ready p profile initial a b pre larger extension e complete w constraints
      event operation member selected
    exact ⟨thread,event,operation,access,inOriginal,here,selected,write,ready.2 access (Or.inr write),
      (program_access_physical_iff p profile initial a b pre larger extension e complete w constraints
        event operation access member selected (Or.inr write) physical value).mpr actual⟩
  · rw [observer] at write;cases write

#print axioms program_memory_ready
#print axioms program_access_physical_iff
#print axioms graph_write_from_original_access
end AmpereTiledMatmul.NativeFrame
