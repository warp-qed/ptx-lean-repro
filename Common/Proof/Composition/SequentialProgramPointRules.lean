import Common.Proof.Composition.SequentialMemoryOrderingRules

namespace PTX.Model.SequentialMemoryPlan
variable {stages : List SequentialStage} {initial final : InitialMemory}
set_option autoImplicit false

theorem graph_program_point_at_stage (memory : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (stage : Nat) (snapshot : SequentialSnapshot) (found : trace.snapshots[stage]?=some snapshot)
    (localId : Fin snapshot.events.length) :
    (memory.graph trace rf co sc).programPoint (trace.offset stage+localId.val)=
      (snapshot.observed.toGraph rf co sc).programPoint localId.val := by
  have globalEvent:=memory.graph_event_at_stage trace rf co sc stage snapshot found localId
  have localEvent : (snapshot.observed.toGraph rf co sc).event? localId.val=some snapshot.events[localId.val] :=
    List.getElem?_eq_getElem localId.isLt
  simp only [ExecutionGraph.programPoint,globalEvent,localEvent]

/-- The unconditional public identity constraint projects to an actual
snapshot. No guarded memory axiom,read-source relation or local Consistent
predicate is projected by this structural lemma. -/
theorem graph_program_points_at_snapshot (memory : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (stage : Nat) (snapshot : SequentialSnapshot) (found : trace.snapshots[stage]?=some snapshot)
    (points : (memory.graph trace rf co sc).uniqueProgramPoints) :
    (snapshot.observed.toGraph rf co sc).uniqueProgramPoints := by
  intro first last point left right
  cases leftEvent : (snapshot.observed.toGraph rf co sc).event? first with
  | none=>simp [ExecutionGraph.programPoint,leftEvent] at left
  | some firstEvent=>
    cases rightEvent : (snapshot.observed.toGraph rf co sc).event? last with
    | none=>simp [ExecutionGraph.programPoint,rightEvent] at right
    | some lastEvent=>
      have leftBound:=(List.getElem?_eq_some_iff.mp leftEvent).1
      have rightBound:=(List.getElem?_eq_some_iff.mp rightEvent).1
      let firstId : Fin snapshot.events.length:=⟨first,leftBound⟩
      let lastId : Fin snapshot.events.length:=⟨last,rightBound⟩
      have globalLeft:=(memory.graph_program_point_at_stage trace rf co sc stage snapshot found firstId).trans left
      have globalRight:=(memory.graph_program_point_at_stage trace rf co sc stage snapshot found lastId).trans right
      have same:=points (trace.offset stage+first) (trace.offset stage+last) point globalLeft globalRight
      omega

#print axioms graph_program_point_at_stage
#print axioms graph_program_points_at_snapshot
end PTX.Model.SequentialMemoryPlan
