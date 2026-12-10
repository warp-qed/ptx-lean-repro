import Common.Proof.Composition.SequentialMemoryGraphRules
import Common.Proof.Composition.SequentialMemoryOrderingRules
import Common.Proof.Witness.IndependentWriterWitnessRules

namespace PTX.Model.SequentialMemoryPlan
variable {stages : List SequentialStage} {initial final : InitialMemory}
set_option autoImplicit false

/-- Actual common events preserve properties of their actual source
snapshot. No local Consistent is inferred or required;the caller supplies
the concrete snapshot evidence used for an existential construction. -/
theorem graph_event_property (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (predicate : Event SymbolicByte → Prop)
    (localProperty : ∀ snapshot∈trace.snapshots,∀ id event,
      (IndependentWriterWitness.baseGraph snapshot.observed).event? id=some event → predicate event)
    (id : Nat) (event : Event SymbolicByte)
    (found : (plan.graph trace rf co sc).event? id=some event) : predicate event := by
  rw [plan.graph_event] at found
  cases locatedFound : trace.locate id with
  | none=>simp [locatedFound] at found
  | some located=>
    simp only [locatedFound,Option.map_some,Option.some.injEq] at found
    subst event
    have snapshotFound:=trace.locate_snapshot id located locatedFound
    have member : located.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨located.stage,snapshotFound⟩
    have localFound : (IndependentWriterWitness.baseGraph located.snapshot.observed).event? located.localId.val=
        some located.event:=List.getElem?_eq_getElem located.localId.isLt
    exact localProperty located.snapshot member located.localId.val located.event localFound

theorem graph_plain_of_local_evidence (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed) :
    (plan.graph trace rf co sc).PlainEvents := by
  exact graph_event_property plan trace rf co sc PlainEvent
    (fun snapshot member=>(evidence snapshot member).plain)

theorem graph_ownership_of_local_evidence (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed) :
    (plan.graph trace rf co sc).eventOwnership := by
  exact graph_event_property plan trace rf co sc Event.ownershipOK
    (fun snapshot member=>(evidence snapshot member).ownership)

theorem graph_no_release_of_local_evidence (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed) :
    ∀ id event,(plan.graph trace rf co sc).event? id=some event → event.hasRelease=false := by
  exact graph_event_property plan trace rf co sc (fun event=>event.hasRelease=false)
    (fun snapshot member=>(evidence snapshot member).noRelease)

#print axioms graph_event_property
#print axioms graph_plain_of_local_evidence
#print axioms graph_ownership_of_local_evidence
#print axioms graph_no_release_of_local_evidence
end PTX.Model.SequentialMemoryPlan
