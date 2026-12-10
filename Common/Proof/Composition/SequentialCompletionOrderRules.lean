import Common.Proof.Composition.SequentialHistoryOrderRules

namespace PTX.Model
set_option autoImplicit false
namespace ExecutionGraph
variable {Byte : Type}

theorem completion_same_launch (g : ExecutionGraph Byte) (x y : Nat)
    (edge : g.completionSW x y) :
    ∃ a b,g.event? x=some a ∧ g.event? y=some b ∧
      a.origin.owningLaunch=b.origin.owningLaunch := by
  rcases edge with ⟨a,b,p,launch,ha,hb,oa,_,ob,_,same⟩ |
    ⟨a,b,launch,address,ha,hb,oa,_,ob,_⟩ |
    ⟨a,b,p,launch,ha,hb,oa,_,ob,_,same⟩ |
    ⟨a,b,thread,instruction,agent,slot,launch,ha,hb,oa,ob,_,same⟩
  · exact ⟨a,b,ha,hb,by simpa only [oa,ob,EventOrigin.owningLaunch] using same⟩
  · exact ⟨a,b,ha,hb,by simp only [oa,ob,EventOrigin.owningLaunch]⟩
  · exact ⟨a,b,ha,hb,by simpa only [oa,ob,EventOrigin.owningLaunch] using same.symm⟩
  · exact ⟨a,b,ha,hb,by simpa only [oa,ob,EventOrigin.owningLaunch] using same⟩

theorem completion_of_same_events (g h : ExecutionGraph Byte)
    (x y i j : Nat) (a b : Event Byte)
    (gx : g.event? x=some a) (gy : g.event? y=some b)
    (hi : h.event? i=some a) (hj : h.event? j=some b)
    (edge : g.completionSW x y) : h.completionSW i j := by
  simpa only [completionSW,gx,gy,hi,hj] using edge
end ExecutionGraph

namespace SequentialMemoryPlan
variable {stages : List SequentialStage} {initial final : InitialMemory}

/-- Every existing single-launch completion edge is confined to its actual
launch and preserves its verified local order in the shared history. -/
theorem graph_completion_forward (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (launches : (trace.snapshots.map (·.launch)).Nodup)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (owners : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event →
        event.origin.owningLaunch=snapshot.launch) :
    ∀ first last,(plan.graph trace rf co sc).completionSW first last → first<last := by
  intro first last edge
  obtain ⟨a,b,ha,hb,sameLaunch⟩:=ExecutionGraph.completion_same_launch _ first last edge
  obtain ⟨left,leftFound,leftEvent⟩:=located_of_graph_event plan trace rf co sc first a ha
  obtain ⟨right,rightFound,rightEvent⟩:=located_of_graph_event plan trace rf co sc last b hb
  have launchEq : left.event.origin.owningLaunch=right.event.origin.owningLaunch := by
    rw [leftEvent,rightEvent];exact sameLaunch
  have sameStage:=same_stage_of_launch trace launches owners first last left right leftFound rightFound launchEq
  have leftSnapshot:=trace.locate_snapshot first left leftFound
  have rightSnapshot:=trace.locate_snapshot last right rightFound
  rw [←sameStage] at rightSnapshot
  have sameSnapshot : right.snapshot=left.snapshot:=Option.some.inj (rightSnapshot.symm.trans leftSnapshot)
  have member : left.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨left.stage,leftSnapshot⟩
  let li : Nat:=left.localId.val
  let ri : Nat:=right.localId.val
  have le : (IndependentWriterWitness.baseGraph left.snapshot.observed).event? li=some a :=
    (List.getElem?_eq_getElem left.localId.isLt).trans (congrArg some leftEvent)
  have re : (IndependentWriterWitness.baseGraph right.snapshot.observed).event? ri=some b :=
    (List.getElem?_eq_getElem right.localId.isLt).trans (congrArg some rightEvent)
  rw [sameSnapshot] at re
  have localEdge:=ExecutionGraph.completion_of_same_events _ _ first last li ri a b ha hb le re edge
  have localOrder:=(evidence left.snapshot member).completionForward li ri localEdge
  have leftIndex:=trace.locate_eventIndex first left leftFound
  have rightIndex:=trace.locate_eventIndex last right rightFound
  change trace.offset left.stage+li=first at leftIndex
  change trace.offset right.stage+ri=last at rightIndex
  rw [←sameStage] at rightIndex
  omega

#print axioms graph_completion_forward
end SequentialMemoryPlan
#print axioms ExecutionGraph.completion_same_launch
#print axioms ExecutionGraph.completion_of_same_events
end PTX.Model
