import Kernels.HopperMatmul.WriteSpaceOutputProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem graph_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (found : (w.graph e).memory? id=some operation) :
    (∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte),
      event∈e.execution.threadEvents thread ∧ (w.graph e).event? id=some event ∧ event.memory?=some operation) ∨
    (∃ site∈e.domain.sites,
      operation=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (w.graph e).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  cases here : (w.graph e).event? id with
  | none=>simp [ExecutionGraph.memory?,here] at found
  | some event=>
    have memoryHere : event.memory?=some operation:=by simpa [ExecutionGraph.memory?,here] using found
    have member : event∈e.events:=List.mem_of_getElem? here
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
    rcases member with ((start | raw) | finish) | observed
    · subst event;cases memoryHere
    · obtain ⟨thread,inThread⟩:=(e.execution.event_mem event).mp raw
      exact Or.inl ⟨thread,event,inThread,rfl,memoryHere⟩
    · subst event;cases memoryHere
    · obtain ⟨site,inDomain,equal⟩:=List.mem_map.mp observed
      subst event
      exact Or.inr ⟨site,inDomain,(Option.some.inj memoryHere).symm,rfl⟩

/-- Global/shared write addresses cannot resolve to the separate ABI
parameter allocation, for arbitrary loaded pointers and transfer maps. -/
theorem writable_byte_not_parameter (p : Params) (access : MemoryAccess SymbolicByte)
    (spaces : WritableSpace access.footprint.space) (byte : PhysicalByte) (value : SymbolicByte)
    (written : access.atPhysical (memory p).layout byte value) : byte.allocation≠3 := by
  obtain ⟨address,atAddress,layout⟩:=written
  have contains : access.footprint.contains address := by
    by_contra absent
    simp [MemoryAccess.atAddress,absent] at atAddress
  cases space : access.footprint.space <;> simp only [space,WritableSpace] at spaces
  case global device=>
    have addressSpace:=contains.1.trans space
    simp only [memory,addressSpace] at layout
    repeat' split at layout
    all_goals cases layout <;> simp
  case shared owner=>
    have addressSpace:=contains.1.trans space
    simp only [memory,addressSpace] at layout
    split at layout
    all_goals cases layout <;> simp

theorem parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (offset id : Nat) (value : SymbolicByte) :
    ¬(w.graph e).toByteGraph.writes id ⟨3,offset⟩ value := by
  intro written
  obtain ⟨operation,found,access,write,address,atAddress,layout⟩:=written
  rcases graph_memory_cases p profile initial e w id operation found with
    ⟨thread,event,inThread,eventHere,memoryHere⟩ | ⟨site,inDomain,rfl,eventHere⟩
  · have spaces:=complete_thread_write_spaces p profile thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread) event operation access inThread memoryHere write
    exact writable_byte_not_parameter p access spaces ⟨3,offset⟩ value ⟨address,atAddress,layout⟩ rfl
  · cases write

theorem parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (offset id : Nat) :
    ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) id ⟨3,offset⟩ := by
  rintro (⟨write,value,written,_,_⟩ | ⟨write,other,value,otherValue,written,_,_,_⟩)
  · exact parameter_unwritten p profile initial e w complete offset write value written
  · exact parameter_unwritten p profile initial e w complete offset write value written

#print axioms graph_memory_cases
#print axioms writable_byte_not_parameter
#print axioms parameter_unwritten
#print axioms parameter_untainted
end HopperMatmul
