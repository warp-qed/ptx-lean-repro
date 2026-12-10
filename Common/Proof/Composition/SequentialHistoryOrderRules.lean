import Common.Proof.Composition.SequentialProgramIdentityRules

namespace PTX.Model
set_option autoImplicit false
namespace SequentialMemoryPlan
variable {stages : List SequentialStage} {initial final : InitialMemory}

/-- Equal launch owners in a launch-distinct history identify the same
actual snapshot. This is an indexing fact, not a new synchronization edge. -/
theorem same_stage_of_launch (trace : SequentialTrace stages initial final)
    (launches : (trace.snapshots.map (·.launch)).Nodup)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch)
    (first last : Nat) (left right : SequentialLocatedEvent)
    (leftFound : trace.locate first=some left) (rightFound : trace.locate last=some right)
    (sameLaunch : left.event.origin.owningLaunch=right.event.origin.owningLaunch) :
    left.stage=right.stage := by
  have leftSnapshot:=trace.locate_snapshot first left leftFound
  have rightSnapshot:=trace.locate_snapshot last right rightFound
  have leftMember : left.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨left.stage,leftSnapshot⟩
  have rightMember : right.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨right.stage,rightSnapshot⟩
  have leftEvent : (IndependentWriterWitness.baseGraph left.snapshot.observed).event? left.localId.val=some left.event :=
    List.getElem?_eq_getElem left.localId.isLt
  have rightEvent : (IndependentWriterWitness.baseGraph right.snapshot.observed).event? right.localId.val=some right.event :=
    List.getElem?_eq_getElem right.localId.isLt
  have same : left.snapshot.launch=right.snapshot.launch :=
    (owners left.snapshot leftMember left.localId.val left.event leftEvent).symm.trans
      (sameLaunch.trans (owners right.snapshot rightMember right.localId.val right.event rightEvent))
  have leftMap : (trace.snapshots.map (·.launch))[left.stage]?=some left.snapshot.launch := by
    simp only [List.getElem?_map,leftSnapshot,Option.map_some]
  have rightMap : (trace.snapshots.map (·.launch))[right.stage]?=some right.snapshot.launch := by
    simp only [List.getElem?_map,rightSnapshot,Option.map_some]
  have leftBound:=(List.getElem?_eq_some_iff.mp leftMap).1
  exact (List.Nodup.getElem?_inj leftBound launches).mp
    (leftMap.trans ((congrArg some same).trans rightMap.symm))

theorem located_of_graph_event (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (event : Event SymbolicByte)
    (found : (plan.graph trace rf co sc).event? id=some event) :
    ∃ located,trace.locate id=some located ∧ located.event=event := by
  rw [plan.graph_event] at found
  cases actual : trace.locate id with
  | none=>simp [actual] at found
  | some located=>
    simp only [actual,Option.map_some,Option.some.injEq] at found
    exact ⟨located,rfl,found⟩

/-- Actual local program-order evidence lifts through the injective history
indices. The proof only uses the original per-thread order relation. -/
theorem graph_po_forward (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (launches : (trace.snapshots.map (·.launch)).Nodup)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) :
    ∀ first last,(plan.graph trace rf co sc).po first last → first<last := by
  intro first last ordered
  obtain ⟨p,q,firstPoint,lastPoint,before⟩:=ordered
  have located_point (id : Nat) (point : ProgramPoint)
      (present : (plan.graph trace rf co sc).programPoint id=some point) :
      ∃ located,trace.locate id=some located := by
    unfold ExecutionGraph.programPoint at present
    rw [plan.graph_event] at present
    cases found : trace.locate id with
    | none=>simp [found] at present
    | some located=>exact ⟨located,rfl⟩
  obtain ⟨left,leftFound⟩:=located_point first p firstPoint
  obtain ⟨right,rightFound⟩:=located_point last q lastPoint
  have lp:=(graph_point_at_location plan trace rf co sc first left leftFound p).mp firstPoint
  have rp:=(graph_point_at_location plan trace rf co sc last right rightFound q).mp lastPoint
  have le : (IndependentWriterWitness.baseGraph left.snapshot.observed).event? left.localId.val=some left.event :=
    List.getElem?_eq_getElem left.localId.isLt
  have re : (IndependentWriterWitness.baseGraph right.snapshot.observed).event? right.localId.val=some right.event :=
    List.getElem?_eq_getElem right.localId.isLt
  have leftProgram : left.event.programPoint=some p := by
    simpa only [ExecutionGraph.programPoint,le,Option.bind_some] using lp
  have rightProgram : right.event.programPoint=some q := by
    simpa only [ExecutionGraph.programPoint,re,Option.bind_some] using rp
  have launchesSame : left.event.origin.owningLaunch=right.event.origin.owningLaunch := by
    rw [←program_point_owning_launch left.event p leftProgram,
      ←program_point_owning_launch right.event q rightProgram,before.1]
  have sameStage:=same_stage_of_launch trace launches owners first last left right leftFound rightFound launchesSame
  have leftSnapshot:=trace.locate_snapshot first left leftFound
  have rightSnapshot:=trace.locate_snapshot last right rightFound
  rw [←sameStage] at rightSnapshot
  have sameSnapshot : right.snapshot=left.snapshot:=Option.some.inj (rightSnapshot.symm.trans leftSnapshot)
  have member : left.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨left.stage,leftSnapshot⟩
  let li : Nat:=left.localId.val
  let ri : Nat:=right.localId.val
  change (IndependentWriterWitness.baseGraph left.snapshot.observed).programPoint li=some p at lp
  change (IndependentWriterWitness.baseGraph right.snapshot.observed).programPoint ri=some q at rp
  rw [sameSnapshot] at rp
  have orderedLocal : li<ri:=(evidence left.snapshot member).poForward li ri ⟨p,q,lp,rp,before⟩
  have leftIndex:=trace.locate_eventIndex first left leftFound
  have rightIndex:=trace.locate_eventIndex last right rightFound
  change trace.offset left.stage+li=first at leftIndex
  change trace.offset right.stage+ri=last at rightIndex
  rw [←sameStage] at rightIndex
  omega

#print axioms same_stage_of_launch
#print axioms located_of_graph_event
#print axioms graph_po_forward
end SequentialMemoryPlan
end PTX.Model
