import Common.PTX.Observation.Observation
namespace PTX.Model.ObservedExecution
/-- Every memory event of an observed execution is an actual interpreter
event or one of its actual domain's synthetic global observations. -/
theorem memory_event_source {kernel : KernelLaunch} (observed : ObservedExecution kernel)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (member : event∈observed.events) (memoryEvent : event.memory?=some operation) :
    event∈observed.execution.events ∨ ∃ site,site∈observed.domain.sites ∧
      event=observerEvent kernel.geometry.launch site (observed.observed site.physical) := by
  simp only [events,List.mem_append,List.mem_singleton] at member
  rcases member with ((rfl | actual) | rfl) | observer
  · cases memoryEvent
  · exact Or.inl actual
  · cases memoryEvent
  · obtain ⟨site,member,equal⟩:=List.mem_map.mp observer
    exact Or.inr ⟨site,member,equal.symm⟩
#print axioms memory_event_source
end PTX.Model.ObservedExecution
