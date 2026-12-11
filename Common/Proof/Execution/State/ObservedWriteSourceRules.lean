import Common.PTX.Observation.Observation
namespace PTX.Model.ObservedExecution
/-- Completion boundaries and logical observations introduce no writes.
Any written facet in the observed graph belongs to the actual interpreter run. -/
theorem write_event_in_execution {kernel : KernelLaunch} (observed : ObservedExecution kernel)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈observed.events)
    (memoryEvent : event.memory?=some operation) (writing : operation.write=some access) :
    event∈observed.execution.events := by
  simp only [events,List.mem_append,List.mem_singleton] at member
  rcases member with ((rfl | actual) | rfl) | observer
  · cases memoryEvent
  · exact actual
  · cases memoryEvent
  · obtain ⟨site,_,rfl⟩:=List.mem_map.mp observer
    cases memoryEvent
    cases writing
#print axioms write_event_in_execution
end PTX.Model.ObservedExecution
