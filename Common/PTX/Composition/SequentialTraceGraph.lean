import Common.PTX.MemoryModel.Axioms.MemoryAxioms
import Common.PTX.Composition.SequentialTraceIndexRules

namespace PTX.Model.SequentialTrace
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000
variable {stages : List SequentialStage} {initial final : InitialMemory}

/-- Fallback metadata for the empty or singleton graph. Every queried
historical event still uses its own actual launch layout. -/
noncomputable def firstLayout (trace : SequentialTrace stages initial final) : Layout :=
  match trace.snapshots with
  | []=>fun _=>none
  | snapshot::_=>snapshot.kernel.memory.layout

noncomputable def eventContexts (trace : SequentialTrace stages initial final) (id : Nat) : Layout :=
  match trace.locate id with
  | none=>trace.firstLayout
  | some located=>located.layout

/-- The SAME common graph uses actual event contexts for multi-launch
histories. Singleton normalization preserves the original graph exactly.
This raw representation asserts no history consistency or private framing. -/
noncomputable def graph (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ExecutionGraph SymbolicByte :=
  { events:=trace.events,layout:=trace.firstLayout,initial:=trace.initialImage,
    rf:=rf,co:=co,sc:=sc,
    eventLayouts:=if trace.snapshots.length≤1 then none else some trace.eventContexts }

theorem graph_event (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (id : Nat) :
    (trace.graph rf co sc).event? id=(trace.locate id).map (·.event) :=
  events_lookup trace id

theorem graph_memory (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (id : Nat) :
    (trace.graph rf co sc).memory? id=
      (trace.locate id).bind (fun located=>located.event.memory?) := by
  rw [ExecutionGraph.memory?,graph_event]
  cases trace.locate id <;> rfl

/-- No common-layout or address-agreement hypothesis is needed. -/
theorem graph_layoutAt (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located) :
    (trace.graph rf co sc).layoutAt id=located.layout := by
  by_cases singleton : trace.snapshots.length≤1
  · have member:=locate_snapshot trace id located found
    have bounded:=(List.getElem?_eq_some_iff.mp member).1
    have zero : located.stage=0 := by omega
    rw [zero] at member
    cases snapshotsFound : trace.snapshots with
    | nil=>simp [snapshotsFound] at member
    | cons first rest=>
      simp only [snapshotsFound,List.getElem?_cons_zero,Option.some.injEq] at member
      have singletonNow : (first::rest).length≤1 := by
        simpa only [snapshotsFound] using singleton
      simp only [graph,ExecutionGraph.layoutAt,firstLayout,snapshotsFound,if_pos singletonNow]
      exact congrArg (fun snapshot=>snapshot.kernel.memory.layout) member
  · simp only [graph,ExecutionGraph.layoutAt,if_neg singleton,eventContexts,found]

theorem graph_reads (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (trace.graph rf co sc).toByteGraph.reads id byte value ↔
      trace.reads id byte value := by
  change (∃ operation,(trace.graph rf co sc).memory? id=some operation ∧
    operation.reads ((trace.graph rf co sc).layoutAt id) byte value) ↔ _
  rw [graph_memory]
  cases found : trace.locate id with
  | none=>simp [found,reads]
  | some located=>
    simp only [Option.bind_some]
    rw [graph_layoutAt trace rf co sc id located found]
    constructor
    · rintro ⟨operation,record,physical⟩
      exact ⟨located,operation,found,record,physical⟩
    · rintro ⟨other,operation,lookup,record,physical⟩
      have same : located=other:=Option.some.inj (found.symm.trans lookup)
      subst other
      exact ⟨operation,record,physical⟩

theorem graph_writes (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) :
    (trace.graph rf co sc).toByteGraph.writes id byte value ↔
      trace.writes id byte value := by
  change (∃ operation,(trace.graph rf co sc).memory? id=some operation ∧
    operation.writes ((trace.graph rf co sc).layoutAt id) byte value) ↔ _
  rw [graph_memory]
  cases found : trace.locate id with
  | none=>simp [found,writes]
  | some located=>
    simp only [Option.bind_some]
    rw [graph_layoutAt trace rf co sc id located found]
    constructor
    · rintro ⟨operation,record,physical⟩
      exact ⟨located,operation,found,record,physical⟩
    · rintro ⟨other,operation,lookup,record,physical⟩
      have same : located=other:=Option.some.inj (found.symm.trans lookup)
      subst other
      exact ⟨operation,record,physical⟩

theorem graph_po (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first last : Nat) :
    (trace.graph rf co sc).po first last ↔ trace.po first last := by
  simp only [ExecutionGraph.po,ExecutionGraph.programPoint,graph_event,po]
  cases left : trace.locate first <;> cases right : trace.locate last <;> simp

/-- Any actual historical write is a source in the same common ByteGraph,
using that write's own address context rather than a successor's layout. -/
theorem graph_source_at_stage (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (member : trace.snapshots[stage]?=some snapshot)
    (localId : Fin snapshot.events.length) (byte : PhysicalByte) (value : SymbolicByte) :
    (trace.graph rf co sc).toByteGraph.sourceValue byte
        (.event (trace.offset stage+localId.val)) value ↔
      (snapshot.observed.toGraph rf co sc).toByteGraph.writes localId.val byte value := by
  change (trace.graph rf co sc).toByteGraph.writes _ byte value ↔ _
  rw [graph_writes trace, writes_at_stage trace stage snapshot member localId]

theorem graph_singleton {stage : SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (cons head (nil head.observe)).graph rf co sc=head.toGraph rf co sc := by
  unfold graph
  rw [events_cons,events_nil,List.append_nil]
  rfl

/-- Same guarded common ValueAgreement,now for arbitrary actual history
layouts. No source is selected automatically and no visibility is assumed. -/
theorem selected_history_source_value (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat)
    (laws : (trace.graph rf co sc).toByteGraph.MemoryAxioms (trace.graph rf co sc).po cause)
    (noMixed : (trace.graph rf co sc).toByteGraph.noMixedSizeRace (trace.graph rf co sc).po cause)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (member : trace.snapshots[stage]?=some snapshot)
    (localId : Fin snapshot.events.length) (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : trace.reads read byte value)
    (untainted : ¬ (trace.graph rf co sc).toByteGraph.tainted (trace.graph rf co sc).po cause read byte)
    (selected : rf byte (.event (trace.offset stage+localId.val)) read) :
    (snapshot.observed.toGraph rf co sc).toByteGraph.writes localId.val byte value := by
  have physicalRead:=(graph_reads trace rf co sc read byte value).mpr reading
  have source:=(laws noMixed).values read byte (.event (trace.offset stage+localId.val))
    value physicalRead untainted selected
  exact (graph_source_at_stage trace rf co sc stage snapshot member localId byte value).mp source

#print axioms graph_layoutAt
#print axioms graph_reads
#print axioms graph_writes
#print axioms graph_singleton
#print axioms selected_history_source_value
end PTX.Model.SequentialTrace
