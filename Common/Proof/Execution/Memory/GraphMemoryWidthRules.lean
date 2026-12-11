import Common.Proof.Execution.State.UnifiedMemoryWidthRules
import Common.PTX.Observation.Observation

namespace PTX.Model.ExecutionCandidate
variable {kernel : KernelLaunch}

/-- Width facts come from each real thread prefix;concatenation imposes
no additional execution/scheduling order. -/
theorem events_memory_widths (execution : ExecutionCandidate kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program) :
    MachineState.MemoryEventsTensorMapWidthSeparated execution.events := by
  intro event operation member selected
  obtain ⟨thread,inside⟩:=(execution.event_mem event).mp member
  exact MachineState.run_memory_widths kernel.program kernel.geometry thread kernel.profile
    kernel.memory (execution.oracle thread) (execution.steps thread) readOnly event operation inside selected

end PTX.Model.ExecutionCandidate

namespace PTX.Model.ObservedExecution
variable {kernel : KernelLaunch}

/-- Existing observation events are read-only generic accesses. This proves
only the event inventory's width property,no observed value or visibility. -/
theorem events_memory_widths (execution : ObservedExecution kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program) :
    MachineState.MemoryEventsTensorMapWidthSeparated execution.events := by
  intro event operation member selected
  simp only [events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observation
  · subst event;cases selected
  · exact execution.execution.events_memory_widths readOnly event operation raw selected
  · subst event;cases selected
  · obtain ⟨site,inside,same⟩:=List.mem_map.mp observation
    subst event
    cases selected
    apply MemoryOperation.tensorMapWidthSeparated_of_not_tensormap _ (by intro impossible;cases impossible)
    intro chosen writing;cases writing

/-- Actual graph width classification for arbitrary Oracle/prefixes/rf/co/sc in a structurally read-only descriptor program.
Neither Pre,Consistent,Complete or assumed data value is used; the displayed program scope is required. -/
theorem graph_memory_widths (execution : ObservedExecution kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (selected : (execution.toGraph rf co sc).memory? id=some operation) :
    operation.TensorMapWidthSeparated := by
  cases found : (execution.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,found] at selected
  | some event=>
    have memory : event.memory?=some operation := by
      simpa only [ExecutionGraph.memory?,found,Option.bind_some] using selected
    exact execution.events_memory_widths readOnly event operation (List.mem_of_getElem? found) memory

/-- Uniform conflict cannot involve an actual128B read-only tensor-map event:
it would require a128B write,but every actual write component is≤16B.
This discharges the earlier proof-side shape obligation for actual runs of programs with no descriptor mutation,
without introducing an admission filter,Kernel Pre or candidate constraint. -/
theorem graph_uniform_conflicts_avoid_tensormap (execution : ObservedExecution kernel)
    (readOnly : MachineState.ProgramReadOnlyTensorMaps kernel.program)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (execution.toGraph rf co sc).UniformConflictsAvoidTensorMap :=
  (execution.toGraph rf co sc).uniform_conflicts_avoid_tensormap_of_separated_widths
    (execution.graph_memory_widths readOnly rf co sc)

#print axioms events_memory_widths
#print axioms graph_memory_widths
#print axioms graph_uniform_conflicts_avoid_tensormap
end PTX.Model.ObservedExecution
