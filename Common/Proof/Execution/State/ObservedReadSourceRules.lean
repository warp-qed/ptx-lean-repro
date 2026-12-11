import Common.PTX.Observation.Observation
namespace PTX.Model.ObservedExecution
/-- Logical observations read global memory only;any non-global read in the
observed graph is emitted by the actual interpreter execution. -/
theorem non_global_read_event_in_execution {kernel : KernelLaunch} (observed : ObservedExecution kernel)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈observed.events)
    (memoryEvent : event.memory?=some operation) (reading : operation.read=some access)
    (nonGlobal : ∀ device,access.footprint.space≠.global device) :
    event∈observed.execution.events := by
  simp only [events,List.mem_append,List.mem_singleton] at member
  rcases member with ((rfl | actual) | rfl) | observer
  · cases memoryEvent
  · exact actual
  · cases memoryEvent
  · obtain ⟨site,member,rfl⟩:=List.mem_map.mp observer
    cases memoryEvent
    cases reading
    obtain ⟨device,global⟩:=observed.domain.global site member
    exact False.elim (nonGlobal device global)
#print axioms non_global_read_event_in_execution
end PTX.Model.ObservedExecution
