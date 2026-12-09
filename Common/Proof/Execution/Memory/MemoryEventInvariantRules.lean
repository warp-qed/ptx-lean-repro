import Common.Proof.Execution.Memory.VectorComponentProvenance
import Common.Proof.Execution.State.RegisterMemoryRules
import Common.Proof.Correspondence.AtomicMemoryCorrespondence
import Common.Proof.Correspondence.BulkMemoryCorrespondence

namespace PTX.Model.MachineState

/-- A derived property of interpreter event lists. This is not a new candidate
constraint, supported-opcode filter or Kernel precondition. The remaining
opcode families must also establish it before any whole-run claim is made. -/
def MemoryEventsWellFormedAndMapped (layout : Layout)
    (events : List (Event SymbolicByte)) : Prop :=
  ∀ event operation,event∈events → event.memory?=some operation →
    operation.wellFormed ∧
      ∀ access,(operation.read=some access ∨ operation.write=some access) →
        access.footprint.allocated layout

theorem memory_events_ready_of_fresh (layout : Layout)
    (before after : List (Event SymbolicByte))
    (prior : MemoryEventsWellFormedAndMapped layout before)
    (fresh : ∀ event operation,event∈after → event∉before → event.memory?=some operation →
      operation.wellFormed ∧ ∀ access,
        (operation.read=some access ∨ operation.write=some access) →
          access.footprint.allocated layout) :
    MemoryEventsWellFormedAndMapped layout after := by
  classical
  intro event operation member selected
  by_cases old : event∈before
  · exact prior event operation old selected
  · exact fresh event operation member old selected

theorem memory_events_ready_of_equal (layout : Layout)
    (before after : List (Event SymbolicByte))
    (prior : MemoryEventsWellFormedAndMapped layout before) (frame : after=before) :
    MemoryEventsWellFormedAndMapped layout after := by
  simpa only [frame] using prior

theorem evalLoad_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarLoad)
    (success : s.evalLoad geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,made,_,shape,state⟩ :=
    evalLoad_data_provenance s next geometry thread environment oracle spec success
  apply memory_events_ready_of_fresh _ _ _ prior
  intro event operation member fresh selected
  rw [state] at member
  simp only [writeMemoryValue_events] at member
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | emitted
  · exact False.elim (fresh old)
  · simp only [List.mem_singleton] at emitted
    subst event
    have same:=Option.some.inj selected
    subst operation
    refine ⟨shape,?_⟩
    intro chosen facet
    rcases facet with reading | writing
    · have same:=Option.some.inj reading
      subst chosen
      exact makeMemoryAccess_allocated environment (geometry.threadId thread)
        spec.space raw encoded encoded.size access made
    · cases writing

theorem evalStore_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (spec : ScalarStore)
    (success : s.evalStore geometry thread environment spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  obtain ⟨raw,value,encoded,access,_,_,_,_,_,_,_,_,made,_,_,shape,state⟩ :=
    evalStore_data_provenance s next geometry thread environment spec success
  apply memory_events_ready_of_fresh _ _ _ prior
  intro event operation member fresh selected
  rw [state] at member
  change event∈s.events++[_] at member
  rcases List.mem_append.mp member with old | emitted
  · exact False.elim (fresh old)
  · simp only [List.mem_singleton] at emitted
    subst event
    have same:=Option.some.inj selected
    subst operation
    refine ⟨shape,?_⟩
    intro chosen facet
    rcases facet with reading | writing
    · cases reading
    · have same:=Option.some.inj writing
      subst chosen
      exact makeMemoryAccess_allocated environment (geometry.threadId thread)
        spec.space raw encoded encoded.size access made

theorem evalVectorLoad_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : VectorLoad)
    (success : s.evalVectorLoad geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  obtain ⟨raw,bytes,order,accesses,_,_,_,_,frame,facts⟩ :=
    evalVectorLoad_component_provenance s next geometry thread environment oracle spec success
  apply memory_events_ready_of_fresh _ _ _ prior
  intro event operation member fresh selected
  rw [frame] at member
  rcases List.mem_append.mp member with old | emitted
  · exact False.elim (fresh old)
  · obtain ⟨i,_,same⟩:=List.mem_map.mp emitted
    subst event
    have same:=Option.some.inj selected
    subst operation
    refine ⟨(facts i).2.2,?_⟩
    intro chosen facet
    rcases facet with reading | writing
    · have same:=Option.some.inj reading
      subst chosen
      exact (facts i).2.1
    · cases writing

theorem evalVectorStore_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : VectorStore)
    (success : s.evalVectorStore geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  obtain ⟨raw,bytes,order,accesses,_,_,_,_,frame,facts⟩ :=
    evalVectorStore_component_provenance s next geometry thread environment oracle spec success
  apply memory_events_ready_of_fresh _ _ _ prior
  intro event operation member fresh selected
  rw [frame] at member
  rcases List.mem_append.mp member with old | emitted
  · exact False.elim (fresh old)
  · obtain ⟨i,_,same⟩:=List.mem_map.mp emitted
    subst event
    have same:=Option.some.inj selected
    subst operation
    refine ⟨(facts i).2.2,?_⟩
    intro chosen facet
    rcases facet with reading | writing
    · cases reading
    · have same:=Option.some.inj writing
      subst chosen
      exact (facts i).2.1

/-- Declared register width conversion reuses the same underlying ordinary
memory event list; extension/truncation creates no extra memory operation. -/
theorem evalRegisterMemory_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : RegisterMemoryOpcode)
    (success : s.evalRegisterMemory geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  cases spec with
  | load spec=>
    obtain ⟨loaded,value,written,executed,_,_,state⟩ :=
      evalRegisterLoad_provenance s next geometry thread environment oracle spec success
    have ready:=evalLoad_preserves_memory_ready s loaded geometry thread environment oracle
      spec.load executed prior
    apply memory_events_ready_of_equal _ loaded.events next.events ready
    rw [state]
    exact (declared_write_frame loaded spec.load.type spec.registerWidth spec.load.dst written).2.2.2
  | store spec=>
    obtain ⟨source,written,_,_,executed⟩ :=
      evalRegisterStore_provenance s next geometry thread environment spec success
    exact evalStore_preserves_memory_ready s next geometry thread environment
      {spec.store with value:=.immediate written} executed prior
  | vectorLoad spec=>
    obtain ⟨loaded,written,executed,_,state⟩ :=
      evalRegisterVectorLoad_provenance s next geometry thread environment oracle spec success
    have ready:=evalVectorLoad_preserves_memory_ready s loaded geometry thread environment oracle
      spec.load executed prior
    apply memory_events_ready_of_equal _ loaded.events next.events ready
    rw [state]
    exact (declared_vector_write_frame loaded spec.load.type spec.load.count.lanes
      spec.registerWidth spec.load.destination written).2.2.2
  | vectorStore spec=>
    obtain ⟨values,_,executed⟩ :=
      evalRegisterVectorStore_provenance s next geometry thread environment oracle spec success
    exact evalVectorStore_preserves_memory_ready s next geometry thread environment oracle
      {spec.store with source:=fun i=>.immediate (values i)} executed prior

theorem evalAtomic_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : ScalarAtomic)
    (success : s.evalAtomic geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  apply memory_events_ready_of_fresh _ _ _ prior
  intro event operation member fresh selected
  have facts:=evalAtomic_fresh_memory_shape_and_mapping s next geometry thread environment oracle
    spec event operation success member fresh selected
  exact ⟨facts.1,facts.2.1⟩

theorem evalBulkCopy_preserves_memory_ready
    (s next : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (spec : BulkCopyInstruction)
    (success : s.evalBulkCopy geometry thread environment oracle spec=.ok next)
    (prior : MemoryEventsWellFormedAndMapped environment.layout s.events) :
    MemoryEventsWellFormedAndMapped environment.layout next.events := by
  apply memory_events_ready_of_fresh _ _ _ prior
  intro event operation member fresh selected
  have facts:=evalBulkCopy_fresh_memory_shape_and_mapping s next geometry thread environment oracle
    spec event operation success member fresh selected
  exact ⟨facts.1,fun access facet=>(facts.2 access facet).2.2⟩

#print axioms evalLoad_preserves_memory_ready
#print axioms evalStore_preserves_memory_ready
#print axioms evalVectorLoad_preserves_memory_ready
#print axioms evalVectorStore_preserves_memory_ready
#print axioms evalRegisterMemory_preserves_memory_ready
#print axioms evalAtomic_preserves_memory_ready
#print axioms evalBulkCopy_preserves_memory_ready
end PTX.Model.MachineState
