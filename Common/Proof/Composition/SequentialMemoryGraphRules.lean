import Common.PTX.Composition.SequentialMemoryGraph
import Common.Proof.Composition.SequentialMemoryRules

namespace PTX.Model.SequentialMemoryPlan
variable {stages : List SequentialStage} {incoming final : InitialMemory}

 theorem operation_reads_iff (operation : MemoryOperation SymbolicByte)
    (plan : SequentialMemoryPlan) (trace : SequentialTrace stages incoming final)
    (stage : Nat) (original : Layout) (physical : PhysicalByte) (value : SymbolicByte) :
    operation.reads (plan.layout trace stage original) physical value ↔
      ∃ localByte,plan.resolve trace stage localByte=some physical ∧
        operation.reads original localByte value := by
  constructor
  · rintro ⟨access,selected,actual⟩
    obtain ⟨localByte,resolved,physicalAccess⟩:=
      (access_physical_iff access plan trace stage original physical value).mp actual
    exact ⟨localByte,resolved,access,selected,physicalAccess⟩
  · rintro ⟨localByte,resolved,access,selected,actual⟩
    exact ⟨access,selected,(access_physical_iff access plan trace stage original physical value).mpr
      ⟨localByte,resolved,actual⟩⟩

theorem operation_writes_iff (operation : MemoryOperation SymbolicByte)
    (plan : SequentialMemoryPlan) (trace : SequentialTrace stages incoming final)
    (stage : Nat) (original : Layout) (physical : PhysicalByte) (value : SymbolicByte) :
    operation.writes (plan.layout trace stage original) physical value ↔
      ∃ localByte,plan.resolve trace stage localByte=some physical ∧
        operation.writes original localByte value := by
  constructor
  · rintro ⟨access,selected,actual⟩
    obtain ⟨localByte,resolved,physicalAccess⟩:=
      (access_physical_iff access plan trace stage original physical value).mp actual
    exact ⟨localByte,resolved,access,selected,physicalAccess⟩
  · rintro ⟨localByte,resolved,access,selected,actual⟩
    exact ⟨access,selected,(access_physical_iff access plan trace stage original physical value).mpr
      ⟨localByte,resolved,actual⟩⟩

theorem graph_event (plan : SequentialMemoryPlan) (trace : SequentialTrace stages incoming final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (id : Nat) :
    (plan.graph trace rf co sc).event? id=(trace.locate id).map (·.event) :=
  SequentialTrace.events_lookup trace id

theorem graph_memory (plan : SequentialMemoryPlan) (trace : SequentialTrace stages incoming final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (id : Nat) :
    (plan.graph trace rf co sc).memory? id=
      (trace.locate id).bind (fun located=>located.event.memory?) := by
  rw [ExecutionGraph.memory?,graph_event]
  cases trace.locate id <;> rfl

theorem graph_layoutAt (plan : SequentialMemoryPlan) (trace : SequentialTrace stages incoming final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located) :
    (plan.graph trace rf co sc).layoutAt id=plan.layout trace located.stage located.layout := by
  simp only [graph,ExecutionGraph.layoutAt,eventContexts,found]

theorem graph_reads_at_location (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (physical : PhysicalByte) (value : SymbolicByte) :
    (plan.graph trace rf co sc).toByteGraph.reads id physical value ↔
      ∃ localByte,plan.resolve trace located.stage localByte=some physical ∧
        trace.reads id localByte value := by
  change (∃ operation,(plan.graph trace rf co sc).memory? id=some operation ∧
    operation.reads ((plan.graph trace rf co sc).layoutAt id) physical value) ↔ _
  rw [graph_memory,graph_layoutAt plan trace rf co sc id located found]
  simp only [found,Option.bind_some]
  constructor
  · rintro ⟨operation,record,actual⟩
    obtain ⟨localByte,resolved,physicalAccess⟩:=
      (operation_reads_iff operation plan trace located.stage located.layout physical value).mp actual
    exact ⟨localByte,resolved,located,operation,found,record,physicalAccess⟩
  · rintro ⟨localByte,resolved,other,operation,lookup,record,actual⟩
    have same : located=other:=Option.some.inj (found.symm.trans lookup)
    subst other
    exact ⟨operation,record,(operation_reads_iff operation plan trace located.stage located.layout physical value).mpr
      ⟨localByte,resolved,actual⟩⟩

theorem graph_writes_at_location (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (physical : PhysicalByte) (value : SymbolicByte) :
    (plan.graph trace rf co sc).toByteGraph.writes id physical value ↔
      ∃ localByte,plan.resolve trace located.stage localByte=some physical ∧
        trace.writes id localByte value := by
  change (∃ operation,(plan.graph trace rf co sc).memory? id=some operation ∧
    operation.writes ((plan.graph trace rf co sc).layoutAt id) physical value) ↔ _
  rw [graph_memory,graph_layoutAt plan trace rf co sc id located found]
  simp only [found,Option.bind_some]
  constructor
  · rintro ⟨operation,record,actual⟩
    obtain ⟨localByte,resolved,physicalAccess⟩:=
      (operation_writes_iff operation plan trace located.stage located.layout physical value).mp actual
    exact ⟨localByte,resolved,located,operation,found,record,physicalAccess⟩
  · rintro ⟨localByte,resolved,other,operation,lookup,record,actual⟩
    have same : located=other:=Option.some.inj (found.symm.trans lookup)
    subst other
    exact ⟨operation,record,(operation_writes_iff operation plan trace located.stage located.layout physical value).mpr
      ⟨localByte,resolved,actual⟩⟩

/-- Old real writes remain selectable by the SAME common rf/co, after the
required allocation mapping; the successor initialization does not replace them. -/
theorem graph_source_at_stage (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (stage : Nat) (snapshot : SequentialSnapshot) (member : trace.snapshots[stage]?=some snapshot)
    (localId : Fin snapshot.events.length) (physical : PhysicalByte) (value : SymbolicByte) :
    (plan.graph trace rf co sc).toByteGraph.sourceValue physical
      (.event (trace.offset stage+localId.val)) value ↔
      ∃ localByte,plan.resolve trace stage localByte=some physical ∧
        (snapshot.observed.toGraph rf co sc).toByteGraph.writes localId.val localByte value := by
  change (plan.graph trace rf co sc).toByteGraph.writes _ physical value ↔ _
  rw [graph_writes_at_location plan trace rf co sc _ _
    (SequentialTrace.locate_at_stage trace stage snapshot member localId)]
  exact exists_congr fun byte=>and_congr_right fun _=>
    SequentialTrace.writes_at_stage trace stage snapshot member localId byte value rf co sc

theorem graph_po (plan : SequentialMemoryPlan) (trace : SequentialTrace stages incoming final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (first last : Nat) :
    (plan.graph trace rf co sc).po first last ↔ trace.po first last := by
  simp only [ExecutionGraph.po,ExecutionGraph.programPoint,graph_event,SequentialTrace.po]
  cases left : trace.locate first <;> cases right : trace.locate last <;> simp

/-- Every standalone launch has complete allocation coverage in the identity
realization,irrespective of its Pre,Oracle or termination status. -/
theorem singleLaunch_covers {stage : SequentialStage}
    (head : ObservedExecution (stage.launch incoming)) :
    singleLaunch.Covers (.cons head (.nil head.observe)) := by
  intro id located operation byte value found record accessed
  have member:=SequentialTrace.locate_snapshot (.cons head (.nil head.observe)) id located found
  have bound:=(List.getElem?_eq_some_iff.mp member).1
  have zero : located.stage=0 := by
    simp only [SequentialTrace.snapshots,List.length_cons,List.length_nil] at bound
    omega
  rw [zero,resolve_singleton]
  rfl

#print axioms graph_po
#print axioms singleLaunch_covers

/-- Every original read is retained when allocation admission covers the
actual accesses. A missing mapping is an explicit failed coverage obligation. -/
theorem covered_read_retained (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (coverage : plan.Covers trace)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (localByte : PhysicalByte) (value : SymbolicByte)
    (actual : trace.reads id localByte value) :
    ∃ physical,(plan.graph trace rf co sc).toByteGraph.reads id physical value := by
  obtain ⟨located,operation,found,record,reading⟩:=actual
  have mapped:=coverage id located operation localByte value found record (Or.inl reading)
  obtain ⟨physical,resolved⟩:=Option.isSome_iff_exists.mp mapped
  exact ⟨physical,(graph_reads_at_location plan trace rf co sc id located found physical value).mpr
    ⟨localByte,resolved,located,operation,found,record,reading⟩⟩

theorem covered_write_retained (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (coverage : plan.Covers trace)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (localByte : PhysicalByte) (value : SymbolicByte)
    (actual : trace.writes id localByte value) :
    ∃ physical,(plan.graph trace rf co sc).toByteGraph.writes id physical value := by
  obtain ⟨located,operation,found,record,writing⟩:=actual
  have mapped:=coverage id located operation localByte value found record (Or.inr writing)
  obtain ⟨physical,resolved⟩:=Option.isSome_iff_exists.mp mapped
  exact ⟨physical,(graph_writes_at_location plan trace rf co sc id located found physical value).mpr
    ⟨localByte,resolved,located,operation,found,record,writing⟩⟩

/-- For an injective allocation realization,no other local byte can replace
the original byte's payload through a collision in the allocation table. -/
theorem graph_reads_resolved_iff (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final) (noncollapsing : plan.NonCollapsing)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (localByte physical : PhysicalByte) (resolved : plan.resolve trace located.stage localByte=some physical)
    (value : SymbolicByte) :
    (plan.graph trace rf co sc).toByteGraph.reads id physical value ↔ trace.reads id localByte value := by
  rw [graph_reads_at_location plan trace rf co sc id located found physical value]
  constructor
  · rintro ⟨other,otherResolved,actual⟩
    have same:=plan.resolve_injective noncollapsing trace located.stage other localByte physical otherResolved resolved
    simpa only [same] using actual
  · intro actual;exact ⟨localByte,resolved,actual⟩

/-- ValueAgreement constrains the initial source of this actual history
read to the one registered W0. The total initial map is not allowed to hide
an absent birth image,and later observer snapshots cannot replace this W0. -/
theorem selected_initial_source_value (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages incoming final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat)
    (laws : (plan.graph trace rf co sc).toByteGraph.MemoryAxioms
      (plan.graph trace rf co sc).po cause)
    (noMixed : (plan.graph trace rf co sc).toByteGraph.noMixedSizeRace
      (plan.graph trace rf co sc).po cause)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (physical : PhysicalByte) (value : SymbolicByte)
    (reading : (plan.graph trace rf co sc).toByteGraph.reads id physical value)
    (untainted : ¬(plan.graph trace rf co sc).toByteGraph.tainted
      (plan.graph trace rf co sc).po cause id physical)
    (selected : rf physical .initial id) : plan.initialByte? trace physical=some value := by
  obtain ⟨localByte,resolved,_⟩:=
    (graph_reads_at_location plan trace rf co sc id located found physical value).mp reading
  obtain ⟨_,_,_,_,_,origin⟩:=(plan.resolve_spec trace located.stage localByte physical).mp resolved
  cases actual : plan.initialByte? trace physical with
  | none=>simp only [actual,Option.isSome_none,Bool.false_eq_true] at origin
  | some initialValue=>
    have valueLaw:=(laws noMixed).values id physical .initial value reading untainted selected
    change plan.initialImage trace physical=value at valueLaw
    rw [plan.initialImage_of_resolved_origin trace physical initialValue actual] at valueLaw
    simpa only [valueLaw] using actual

#print axioms covered_read_retained
#print axioms covered_write_retained
#print axioms graph_reads_resolved_iff
#print axioms selected_initial_source_value

#print axioms graph_reads_at_location
#print axioms graph_writes_at_location
#print axioms graph_source_at_stage
end PTX.Model.SequentialMemoryPlan
