import Common.Proof.Composition.SequentialSnapshotEvidenceRules
import Common.PTX.Composition.ProtocolView

namespace PTX.Model
set_option autoImplicit false

theorem program_point_owning_launch (event : Event SymbolicByte) (point : ProgramPoint)
    (here : event.programPoint=some point) : point.thread.launch=event.origin.owningLaunch := by
  rcases event with ⟨origin,kind⟩
  cases origin <;> simp_all [Event.programPoint,EventOrigin.programPoint,EventOrigin.owningLaunch]

namespace SequentialMemoryPlan
variable {stages : List SequentialStage} {initial final : InitialMemory}

theorem graph_point_at_location (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (located : SequentialLocatedEvent) (found : trace.locate id=some located)
    (point : ProgramPoint) :
    (plan.graph trace rf co sc).programPoint id=some point ↔
      (IndependentWriterWitness.baseGraph located.snapshot.observed).programPoint located.localId.val=some point := by
  have globalEvent : (plan.graph trace rf co sc).event? id=some located.event := by
    rw [plan.graph_event,found]
    rfl
  have localEvent : (IndependentWriterWitness.baseGraph located.snapshot.observed).event? located.localId.val=
      some located.event:=List.getElem?_eq_getElem located.localId.isLt
  simp only [ExecutionGraph.programPoint,globalEvent,localEvent,Option.bind_some]

/-- Different real launches have different point owners. Local identity
evidence therefore assembles into global point identity without assuming
CandidateConstraints or any guarded local memory law. -/
theorem graph_points_of_local_evidence (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (launches : (trace.snapshots.map (·.launch)).Nodup)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) :
    (plan.graph trace rf co sc).uniqueProgramPoints := by
  intro first last point firstPoint lastPoint
  have located_point (id : Nat) (present : (plan.graph trace rf co sc).programPoint id=some point) :
      ∃ located,trace.locate id=some located := by
    unfold ExecutionGraph.programPoint at present
    rw [plan.graph_event] at present
    cases found : trace.locate id with
    | none=>simp [found] at present
    | some located=>exact ⟨located,rfl⟩
  obtain ⟨left,leftFound⟩:=located_point first firstPoint
  obtain ⟨right,rightFound⟩:=located_point last lastPoint
  have leftSnapshot:=trace.locate_snapshot first left leftFound
  have rightSnapshot:=trace.locate_snapshot last right rightFound
  have leftMember : left.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨left.stage,leftSnapshot⟩
  have rightMember : right.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨right.stage,rightSnapshot⟩
  have leftEvent : (IndependentWriterWitness.baseGraph left.snapshot.observed).event? left.localId.val=some left.event :=
    List.getElem?_eq_getElem left.localId.isLt
  have rightEvent : (IndependentWriterWitness.baseGraph right.snapshot.observed).event? right.localId.val=some right.event :=
    List.getElem?_eq_getElem right.localId.isLt
  have leftPoint:=(graph_point_at_location plan trace rf co sc first left leftFound point).mp firstPoint
  have rightPoint:=(graph_point_at_location plan trace rf co sc last right rightFound point).mp lastPoint
  have leftProgram : left.event.programPoint=some point := by
    simpa only [ExecutionGraph.programPoint,leftEvent,Option.bind_some] using leftPoint
  have rightProgram : right.event.programPoint=some point := by
    simpa only [ExecutionGraph.programPoint,rightEvent,Option.bind_some] using rightPoint
  have leftLaunch : point.thread.launch=left.snapshot.launch :=
    (program_point_owning_launch left.event point leftProgram).trans
      (owners left.snapshot leftMember left.localId.val left.event leftEvent)
  have rightLaunch : point.thread.launch=right.snapshot.launch :=
    (program_point_owning_launch right.event point rightProgram).trans
      (owners right.snapshot rightMember right.localId.val right.event rightEvent)
  have sameLaunch : left.snapshot.launch=right.snapshot.launch:=leftLaunch.symm.trans rightLaunch
  have leftMap : (trace.snapshots.map (·.launch))[left.stage]?=some left.snapshot.launch := by
    simp only [List.getElem?_map,leftSnapshot,Option.map_some]
  have rightMap : (trace.snapshots.map (·.launch))[right.stage]?=some right.snapshot.launch := by
    simp only [List.getElem?_map,rightSnapshot,Option.map_some]
  have leftBound:=(List.getElem?_eq_some_iff.mp leftMap).1
  have mapSame:=leftMap.trans ((congrArg some sameLaunch).trans rightMap.symm)
  have sameStage : left.stage=right.stage:=(List.Nodup.getElem?_inj leftBound launches).mp mapSame
  rw [←sameStage] at rightSnapshot
  have sameSnapshot : right.snapshot=left.snapshot:=Option.some.inj (rightSnapshot.symm.trans leftSnapshot)
  let leftIndex : Nat:=left.localId.val
  let rightIndex : Nat:=right.localId.val
  change (IndependentWriterWitness.baseGraph left.snapshot.observed).programPoint leftIndex=some point at leftPoint
  change (IndependentWriterWitness.baseGraph right.snapshot.observed).programPoint rightIndex=some point at rightPoint
  rw [sameSnapshot] at rightPoint
  have sameIndex:=(evidence left.snapshot leftMember).points leftIndex rightIndex point leftPoint rightPoint
  have leftId:=trace.locate_eventIndex first left leftFound
  have rightId:=trace.locate_eventIndex last right rightFound
  change trace.offset left.stage+leftIndex=first at leftId
  change trace.offset right.stage+rightIndex=last at rightId
  rw [←sameStage,←sameIndex] at rightId
  exact leftId.symm.trans rightId

#print axioms graph_point_at_location
#print axioms graph_points_of_local_evidence
end SequentialMemoryPlan
#print axioms program_point_owning_launch
end PTX.Model
