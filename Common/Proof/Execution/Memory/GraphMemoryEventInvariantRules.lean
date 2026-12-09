import Common.Proof.Execution.State.UnifiedMemoryEventInvariantRules
import Common.PTX.Observation.Observation

namespace PTX.Model.ExecutionCandidate
variable {kernel : KernelLaunch}

/-- Every actual thread prefix supplies its own operation-shape and mapping
facts; concatenation is only event enumeration, not an extra scheduling order. -/
theorem events_memory_ready (execution : ExecutionCandidate kernel) :
    MachineState.MemoryEventsWellFormedAndMapped kernel.memory.layout execution.events := by
  intro event operation member selected
  obtain ⟨thread,inside⟩:=(execution.event_mem event).mp member
  exact MachineState.run_memory_ready kernel.program kernel.geometry thread kernel.profile
    kernel.memory (execution.oracle thread) (execution.steps thread) event operation inside selected

end PTX.Model.ExecutionCandidate

namespace PTX.Model.ObservedExecution
variable {kernel : KernelLaunch}
open MachineState

/-- Mapping of synthetic observation accesses follows from the existing domain
resolution requirement. This only closes the whole-graph mapping dependency;
it does not assert any observed value, last-writer or nonvacuity property. -/
theorem events_memory_ready (execution : ObservedExecution kernel) :
    MemoryEventsWellFormedAndMapped kernel.memory.layout execution.events := by
  intro event operation member selected
  simp only [events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observation
  · subst event;cases selected
  · exact execution.execution.events_memory_ready event operation raw selected
  · subst event;cases selected
  · obtain ⟨site,inside,same⟩:=List.mem_map.mp observation
    subst event
    cases selected
    refine ⟨by simp [observerEvent,MemoryOperation.wellFormed,MemoryAttributes.wellFormed],?_⟩
    intro chosen facet
    rcases facet with reading | writing
    · have same:=Option.some.inj reading
      subst chosen
      apply Footprint.allocated_of_index
      intro i
      have zero : i=⟨0,by simp [singletonFootprint]⟩ := by
        apply Fin.ext
        have bound:=i.isLt
        change i.val<1 at bound
        change i.val=0
        omega
      subst i
      rw [singletonFootprint_byte,execution.domain.resolved site inside]
      rfl
    · cases writing

/-- All memory operations of the actual final graph are well formed and mapped,
with arbitrary Oracle/prefixes/relations. No Consistent/Complete/Pre assumptions
or instruction-subset hypotheses are needed. -/
theorem graph_memory_ready (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (selected : (execution.toGraph rf co sc).memory? id=some operation) :
    operation.wellFormed ∧ ∀ access,
      (operation.read=some access ∨ operation.write=some access) →
        access.footprint.allocated kernel.memory.layout := by
  cases found : (execution.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,found] at selected
  | some event=>
    have memory : event.memory?=some operation := by
      simpa only [ExecutionGraph.memory?,found,Option.bind_some] using selected
    have member : event∈execution.events:=List.mem_of_getElem? found
    exact execution.events_memory_ready event operation member memory

/-- Unconditional conflict representation correspondence for actual common-model
graphs, including matrix/async effects and synthetic observation reads.
Cause, mixed-size race/taint, coherence and whole ISA faithfulness remain
separate obligations; this theorem does not imply those correspondences. -/
theorem graph_conflict_iff_virtual (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (x y : Nat) :
    (execution.toGraph rf co sc).toByteGraph.conflict x y ↔
      (execution.toGraph rf co sc).toByteGraph.VirtualConflictSpecification x y := by
  apply ByteGraph.conflict_iff_virtual_specification
  · intro id operation endpoint selected
    exact (execution.graph_memory_ready rf co sc id operation selected).1
  · intro id operation access endpoint selected facet
    exact (execution.graph_memory_ready rf co sc id operation selected).2 access facet
  · rfl

#print axioms PTX.Model.ExecutionCandidate.events_memory_ready
#print axioms events_memory_ready
#print axioms graph_memory_ready
#print axioms graph_conflict_iff_virtual
end PTX.Model.ObservedExecution
