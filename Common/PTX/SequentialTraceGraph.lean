import Common.PTX.SequentialTraceIndexRules

namespace PTX.Model.SequentialTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
variable {stages : List SequentialStage} {initial final : InitialMemory}

/-- A raw view in the existing public graph type. This constructor asserts
no consistency, initialization framing or cross-launch proxy protocol. -/
noncomputable def graph (trace : SequentialTrace stages initial final)
    (layout : Layout) (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ExecutionGraph SymbolicByte :=
  ⟨trace.events,layout,trace.initialImage,rf,co,sc⟩

/-- Precisely the virtual bytes actually read or written must retain their
original physical interpretation. No equality of unused/private maps is
required. This is a representation premise, not stream acceptance. -/
noncomputable def AccessLayoutAgreement (trace : SequentialTrace stages initial final)
    (layout : Layout) : Prop :=
  ∀ id located operation,trace.locate id=some located →
    located.event.memory?=some operation →
    ∀ access,(operation.read=some access ∨ operation.write=some access) →
    ∀ address value,access.atAddress address=some value →
      located.layout address=layout address

theorem graph_event (trace : SequentialTrace stages initial final)
    (layout : Layout) (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (id : Nat) :
    (trace.graph layout rf co sc).event? id=(trace.locate id).map (·.event) :=
  events_lookup trace id

theorem graph_memory (trace : SequentialTrace stages initial final)
    (layout : Layout) (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (id : Nat) :
    (trace.graph layout rf co sc).memory? id=
      (trace.locate id).bind (fun located=>located.event.memory?) := by
  rw [ExecutionGraph.memory?,graph_event]
  cases trace.locate id <;> rfl

private theorem access_physical_iff (access : MemoryAccess SymbolicByte)
    (original shared : Layout)
    (agree : ∀ address value,access.atAddress address=some value →
      original address=shared address) (byte : PhysicalByte) (value : SymbolicByte) :
    access.atPhysical shared byte value ↔ access.atPhysical original byte value := by
  constructor
  · rintro ⟨address,payload,mapped⟩
    exact ⟨address,payload,(agree address value payload).trans mapped⟩
  · rintro ⟨address,payload,mapped⟩
    exact ⟨address,payload,(agree address value payload).symm.trans mapped⟩

theorem graph_reads (trace : SequentialTrace stages initial final)
    (layout : Layout) (agree : trace.AccessLayoutAgreement layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (trace.graph layout rf co sc).toByteGraph.reads id byte value ↔
      trace.reads id byte value := by
  change (∃ operation,(trace.graph layout rf co sc).memory? id=some operation ∧
    operation.reads layout byte value) ↔ _
  rw [graph_memory]
  cases found : trace.locate id with
  | none=>simp [found,reads]
  | some located=>
    simp only [Option.bind_some]
    constructor
    · rintro ⟨operation,record,access,selected,physical⟩
      exact ⟨located,operation,found,record,access,selected,
        (access_physical_iff access located.layout layout
          (agree id located operation found record access (Or.inl selected)) byte value).mp physical⟩
    · rintro ⟨other,operation,lookup,record,access,selected,physical⟩
      have same : located=other:=Option.some.inj (found.symm.trans lookup)
      subst other
      exact ⟨operation,record,access,selected,
        (access_physical_iff access located.layout layout
          (agree id located operation found record access (Or.inl selected)) byte value).mpr physical⟩

theorem graph_writes (trace : SequentialTrace stages initial final)
    (layout : Layout) (agree : trace.AccessLayoutAgreement layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (trace.graph layout rf co sc).toByteGraph.writes id byte value ↔
      trace.writes id byte value := by
  change (∃ operation,(trace.graph layout rf co sc).memory? id=some operation ∧
    operation.writes layout byte value) ↔ _
  rw [graph_memory]
  cases found : trace.locate id with
  | none=>simp [found,writes]
  | some located=>
    simp only [Option.bind_some]
    constructor
    · rintro ⟨operation,record,access,selected,physical⟩
      exact ⟨located,operation,found,record,access,selected,
        (access_physical_iff access located.layout layout
          (agree id located operation found record access (Or.inr selected)) byte value).mp physical⟩
    · rintro ⟨other,operation,lookup,record,access,selected,physical⟩
      have same : located=other:=Option.some.inj (found.symm.trans lookup)
      subst other
      exact ⟨operation,record,access,selected,
        (access_physical_iff access located.layout layout
          (agree id located operation found record access (Or.inr selected)) byte value).mpr physical⟩

theorem graph_po (trace : SequentialTrace stages initial final)
    (layout : Layout) (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first last : Nat) :
    (trace.graph layout rf co sc).po first last ↔ trace.po first last := by
  simp only [ExecutionGraph.po,ExecutionGraph.programPoint,graph_event,po]
  cases left : trace.locate first <;> cases right : trace.locate last <;>
    simp

/-- An older actual write is a source in the SAME common ByteGraph.
This neither selects rf/co nor grants visibility or value agreement. -/
theorem graph_source_at_stage (trace : SequentialTrace stages initial final)
    (layout : Layout) (agree : trace.AccessLayoutAgreement layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (member : trace.snapshots[stage]?=some snapshot)
    (localId : Fin snapshot.events.length) (byte : PhysicalByte) (value : SymbolicByte) :
    (trace.graph layout rf co sc).toByteGraph.sourceValue byte
        (.event (trace.offset stage+localId.val)) value ↔
      (snapshot.observed.toGraph rf co sc).toByteGraph.writes localId.val byte value := by
  change (trace.graph layout rf co sc).toByteGraph.writes _ byte value ↔ _
  rw [graph_writes trace layout agree, writes_at_stage trace stage snapshot member localId]

#print axioms graph_reads
#print axioms graph_writes
#print axioms graph_po
#print axioms graph_source_at_stage
/-- With one actual launch the view is exactly the old public graph,
including its entry image, all events and all chosen relations. -/
theorem graph_singleton {stage : SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (cons head (nil head.observe)).graph stage.memory.layout rf co sc=
      head.toGraph rf co sc := by
  unfold graph
  rw [events_cons,events_nil,List.append_nil]
  rfl

theorem accessLayoutAgreement_singleton {stage : SequentialStage}
    (head : ObservedExecution (stage.launch initial)) :
    (cons head (nil head.observe)).AccessLayoutAgreement stage.memory.layout := by
  intro id located operation found record access selected address value payload
  have bounded:=locate_stage_bound (cons head (nil head.observe)) id located found
  have indexZero : located.stage=0 := by
    simp only [List.length_singleton] at bounded
    omega
  have member:=locate_snapshot (cons head (nil head.observe)) id located found
  rw [indexZero] at member
  simp only [snapshots,List.getElem?_cons_zero,Option.some.injEq] at member
  change located.snapshot.kernel.memory.layout address=stage.memory.layout address
  rw [←member]
  rfl

/-- A selected earlier source still owes the ordinary common ValueAgreement
law, including its original mixed-size and taint guards. This is a conditional
memory lemma, not an existence or stream-consistency certificate. -/
theorem selected_history_source_value (trace : SequentialTrace stages initial final)
    (layout : Layout) (agree : trace.AccessLayoutAgreement layout)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat)
    (laws : (trace.graph layout rf co sc).toByteGraph.MemoryAxioms
      (trace.graph layout rf co sc).po cause)
    (noMixed : (trace.graph layout rf co sc).toByteGraph.noMixedSizeRace
      (trace.graph layout rf co sc).po cause)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (member : trace.snapshots[stage]?=some snapshot)
    (localId : Fin snapshot.events.length) (read : Nat)
    (byte : PhysicalByte) (value : SymbolicByte)
    (reading : trace.reads read byte value)
    (untainted : ¬ (trace.graph layout rf co sc).toByteGraph.tainted
      (trace.graph layout rf co sc).po cause read byte)
    (selected : rf byte (.event (trace.offset stage+localId.val)) read) :
    (snapshot.observed.toGraph rf co sc).toByteGraph.writes localId.val byte value := by
  have physicalRead:=(graph_reads trace layout agree rf co sc read byte value).mpr reading
  have source:=(laws noMixed).values read byte
    (.event (trace.offset stage+localId.val)) value physicalRead untainted selected
  exact (graph_source_at_stage trace layout agree rf co sc stage snapshot member
    localId byte value).mp source

#print axioms graph_singleton
#print axioms accessLayoutAgreement_singleton
#print axioms selected_history_source_value
end PTX.Model.SequentialTrace
