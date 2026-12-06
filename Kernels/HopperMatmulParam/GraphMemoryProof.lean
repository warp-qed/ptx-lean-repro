import Kernels.HopperMatmulParam.WriteSpaceProof
namespace HopperMatmulParam
open PTX.Model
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


#print axioms graph_memory_cases
end HopperMatmulParam
