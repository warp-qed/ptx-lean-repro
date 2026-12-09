import Common.PTX.Composition.SequentialTrace

namespace PTX.Model
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem SequentialSnapshot.locations_events (snapshot : SequentialSnapshot) (stage : Nat) :
    (snapshot.locations stage).map (·.event)=snapshot.events := by
  rw [SequentialSnapshot.locations,List.map_ofFn]
  change List.ofFn (fun index : Fin snapshot.events.length=>snapshot.events[index.val])=
    snapshot.events
  exact List.ofFn_getElem

theorem SequentialSnapshot.locations_length (snapshot : SequentialSnapshot) (stage : Nat) :
    (snapshot.locations stage).length=snapshot.events.length := by
  simp [SequentialSnapshot.locations]

theorem SequentialLocatedEvent.afterStage_event (located : SequentialLocatedEvent) :
    located.afterStage.event=located.event := rfl

theorem SequentialLocatedEvent.afterStage_layout (located : SequentialLocatedEvent) :
    located.afterStage.layout=located.layout := rfl

theorem SequentialLocatedEvent.event_in_snapshot (located : SequentialLocatedEvent) :
    located.event∈located.snapshot.events :=
  List.getElem_mem located.localId.isLt

namespace SequentialTrace
variable {stages : List SequentialStage} {initial final : InitialMemory}

theorem events_cons {stage : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (tail : SequentialTrace rest head.observe final) :
    (cons head tail).events=head.events++tail.events := by
  simp only [events,locations,List.map_append,List.map_map,
    SequentialLocatedEvent.afterStage_event,SequentialSnapshot.locations_events]
  rfl

theorem events_nil (memory : InitialMemory) : (nil memory).events=[] := rfl

theorem locate_head {stage : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (tail : SequentialTrace rest head.observe final)
    (id : Fin head.events.length) :
    (cons head tail).locate id.val=some ⟨0,⟨stage.launch initial,head⟩,id⟩ := by
  simp [locate,locations,SequentialSnapshot.locations,SequentialSnapshot.events,
    List.getElem?_append,id.isLt]

theorem locate_tail {stage : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (tail : SequentialTrace rest head.observe final) (id : Nat) :
    (cons head tail).locate (head.events.length+id)=
      (tail.locate id).map (·.afterStage) := by
  simp [locate,locations,SequentialSnapshot.locations,SequentialSnapshot.events,
    List.getElem?_append,Nat.not_lt_of_ge (Nat.le_add_right _ _)]

theorem events_lookup (trace : SequentialTrace stages initial final) (id : Nat) :
    trace.events[id]?=(trace.locate id).map (·.event) := by
  simp [events,locate,List.getElem?_map]

theorem snapshots_launches (trace : SequentialTrace stages initial final) :
    trace.snapshots.map (·.launch)=stages.map (fun stage=>stage.geometry.launch) := by
  induction trace with
  | nil memory=>rfl
  | cons head tail ih=>
    simp only [snapshots,List.map_cons]
    exact congrArg (fun launches=>_::launches) ih

/-- The physical interpretation is exactly that of the event's actual
original launch; a successor cannot substitute its own address map. -/
theorem located_memory_lookup (located : SequentialLocatedEvent)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (located.snapshot.observed.toGraph rf co sc).memory? located.localId.val=
      located.event.memory? := by
  have actual : located.snapshot.observed.events[located.localId.val]?=
      some located.event :=
    List.getElem?_eq_some_iff.mpr ⟨located.localId.isLt,rfl⟩
  simp only [ExecutionGraph.memory?,ExecutionGraph.event?,ObservedExecution.toGraph,actual,
    Option.bind_some]

theorem reads_at_location (trace : SequentialTrace stages initial final) (id : Nat)
    (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (byte : PhysicalByte) (value : SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    trace.reads id byte value ↔
      (located.snapshot.observed.toGraph rf co sc).toByteGraph.reads
        located.localId.val byte value := by
  change (∃ other operation,trace.locate id=some other ∧
    other.event.memory?=some operation ∧ operation.reads other.layout byte value) ↔
      (∃ operation,(located.snapshot.observed.toGraph rf co sc).memory? located.localId.val=
        some operation ∧ operation.reads located.layout byte value)
  rw [located_memory_lookup]
  constructor
  · rintro ⟨other,operation,actual,record,valueAt⟩
    have same : located=other:=Option.some.inj (found.symm.trans actual)
    subst other
    exact ⟨operation,record,valueAt⟩
  · rintro ⟨operation,record,valueAt⟩
    exact ⟨located,operation,found,record,valueAt⟩

theorem writes_at_location (trace : SequentialTrace stages initial final) (id : Nat)
    (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (byte : PhysicalByte) (value : SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    trace.writes id byte value ↔
      (located.snapshot.observed.toGraph rf co sc).toByteGraph.writes
        located.localId.val byte value := by
  change (∃ other operation,trace.locate id=some other ∧
    other.event.memory?=some operation ∧ operation.writes other.layout byte value) ↔
      (∃ operation,(located.snapshot.observed.toGraph rf co sc).memory? located.localId.val=
        some operation ∧ operation.writes located.layout byte value)
  rw [located_memory_lookup]
  constructor
  · rintro ⟨other,operation,actual,record,valueAt⟩
    have same : located=other:=Option.some.inj (found.symm.trans actual)
    subst other
    exact ⟨operation,record,valueAt⟩
  · rintro ⟨operation,record,valueAt⟩
    exact ⟨located,operation,found,record,valueAt⟩

/-- Appending arbitrary actual later stages preserves the older write and
its payload as a source candidate. This is not a claim that an arbitrary
rf/co selection is consistent. -/
theorem historical_head_write {stage : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (tail : SequentialTrace rest head.observe final) (id : Fin head.events.length)
    (byte : PhysicalByte) (value : SymbolicByte)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (written : (head.toGraph rf co sc).toByteGraph.writes id.val byte value) :
    (cons head tail).writes id.val byte value :=
  (writes_at_location (cons head tail) id.val _ (locate_head head tail id)
    byte value rf co sc).mpr written

theorem writes_tail {stage : SequentialStage} {rest : List SequentialStage}
    (head : ObservedExecution (stage.launch initial))
    (tail : SequentialTrace rest head.observe final) (id : Nat)
    (byte : PhysicalByte) (value : SymbolicByte) :
    (cons head tail).writes (head.events.length+id) byte value ↔ tail.writes id byte value := by
  simp only [writes,locate_tail]
  cases found : tail.locate id with
  | none=>simp [found]
  | some located=>
    simp [found,SequentialLocatedEvent.afterStage,SequentialLocatedEvent.event,
      SequentialLocatedEvent.layout]

/-- Flattening does not introduce a cross-thread or cross-launch scheduler. -/
theorem po_same_thread (trace : SequentialTrace stages initial final)
    (first last : Nat) (ordered : trace.po first last) :
    ∃ left right p q,trace.locate first=some left ∧ trace.locate last=some right ∧
      left.event.programPoint=some p ∧ right.event.programPoint=some q ∧
      p.thread=q.thread := by
  obtain ⟨left,right,p,q,hl,hr,hp,hq,before⟩:=ordered
  exact ⟨left,right,p,q,hl,hr,hp,hq,before.1⟩

theorem apiSW_irreflexive (trace : SequentialTrace stages initial final) :
    Rel.Irreflexive trace.apiSW := by
  rintro id ⟨left,right,first,last,adjacent,_⟩
  have same: left=right:=Option.some.inj (first.symm.trans last)
  subst right
  omega

theorem apiSW_not_po (trace : SequentialTrace stages initial final)
    (first last : Nat) (api : trace.apiSW first last) : ¬trace.po first last := by
  obtain ⟨left,right,hl,hr,_,_,_,origin,_,_,_⟩:=api
  rintro ⟨other,lastEvent,p,q,found,_,point,_,_⟩
  have same : left=other:=Option.some.inj (hl.symm.trans found)
  subst other
  simp [Event.programPoint,origin,EventOrigin.programPoint] at point

theorem apiSW_requires_predecessor_completion (trace : SequentialTrace stages initial final)
    (first last : Nat) (api : trace.apiSW first last) :
    ∃ left right,trace.locate first=some left ∧ trace.locate last=some right ∧
      left.stage+1=right.stage ∧ left.snapshot.observed.execution.Complete := by
  obtain ⟨left,right,hl,hr,adjacent,complete,_⟩:=api
  exact ⟨left,right,hl,hr,adjacent,complete⟩

/-- The per-launch certificates are erased to exactly their actual candidates,
not reconstructed from postconditions or from newly selected Oracle values. -/
theorem certified_roundtrip (trace : SequentialTrace stages initial final)
    (certificates : trace.LocalCertificates) (complete : trace.Complete) :
    (trace.toCertifiedHistory certificates complete).toTrace=trace := by
  induction trace with
  | nil memory=>rfl
  | cons head tail ih=>
    simp only [toCertifiedHistory,SequentialHistory.toTrace]
    exact congrArg (SequentialTrace.cons head) (ih certificates.2 complete.2)

end SequentialTrace

theorem SequentialHistory.toTrace_complete {stages : List SequentialStage}
    {initial final : InitialMemory} (history : SequentialHistory stages initial final) :
    history.toTrace.Complete := by
  induction history with
  | nil memory=>trivial
  | cons head consistent complete tail ih=>exact ⟨complete,ih⟩

theorem SequentialHistory.toTrace_localCertificates {stages : List SequentialStage}
    {initial final : InitialMemory} (history : SequentialHistory stages initial final) :
    history.toTrace.LocalCertificates := by
  induction history with
  | nil memory=>trivial
  | cons head consistent complete tail ih=>exact ⟨consistent,ih⟩

theorem SequentialExecution.trace_complete {stages : List SequentialStage}
    {initial final : InitialMemory} (execution : SequentialExecution stages initial final) :
    execution.trace.Complete := execution.history.toTrace_complete

theorem SequentialExecution.trace_launches_nodup {stages : List SequentialStage}
    {initial final : InitialMemory} (execution : SequentialExecution stages initial final) :
    (execution.trace.snapshots.map (·.launch)).Nodup := by
  rw [SequentialTrace.snapshots_launches]
  exact execution.plan.1

theorem SequentialExecution.trace_one_device {stages : List SequentialStage}
    {initial final : InitialMemory} (execution : SequentialExecution stages initial final)
    (first last : SequentialSnapshot)
    (left : first∈execution.trace.snapshots) (right : last∈execution.trace.snapshots) :
    first.launch.device=last.launch.device := by
  have firstMember : first.launch∈stages.map (fun stage=>stage.geometry.launch) := by
    rw [←SequentialTrace.snapshots_launches execution.trace]
    exact List.mem_map.mpr ⟨first,left,rfl⟩
  have lastMember : last.launch∈stages.map (fun stage=>stage.geometry.launch) := by
    rw [←SequentialTrace.snapshots_launches execution.trace]
    exact List.mem_map.mpr ⟨last,right,rfl⟩
  obtain ⟨firstStage,firstHere,firstLaunch⟩:=List.mem_map.mp firstMember
  obtain ⟨lastStage,lastHere,lastLaunch⟩:=List.mem_map.mp lastMember
  rw [←firstLaunch,←lastLaunch]
  exact (execution.plan.2.2 firstStage firstHere lastStage lastHere).1

#print axioms SequentialTrace.events_cons
#print axioms SequentialTrace.reads_at_location
#print axioms SequentialTrace.writes_at_location
#print axioms SequentialTrace.historical_head_write
#print axioms SequentialTrace.writes_tail
#print axioms SequentialTrace.apiSW_not_po
#print axioms SequentialTrace.certified_roundtrip
#print axioms SequentialExecution.trace_complete
end PTX.Model
