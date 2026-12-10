import Common.Proof.Composition.SequentialPayloadTransferRules
import Common.Proof.Composition.SequentialIndexOrderRules

namespace PTX.Model.SequentialMemoryPlan
set_option autoImplicit false
variable {stages : List SequentialStage} {initial final : InitialMemory}

theorem graph_write_from_snapshot (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (write : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (plan.graph trace rf co sc).toByteGraph.writes write byte value) :
    ∃ located localByte,trace.locate write=some located ∧
      plan.resolve trace located.stage localByte=some byte ∧
      (IndependentWriterWitness.baseGraph located.snapshot.observed).toByteGraph.writes
        located.localId.val localByte value := by
  have actualWrite:=written
  obtain ⟨operation,record,_⟩:=written
  change (plan.graph trace rf co sc).memory? write=some operation at record
  rw [plan.graph_memory] at record
  cases found : trace.locate write with
  | none=>simp [found] at record
  | some located=>
    obtain ⟨localByte,resolved,actual⟩:=
      (plan.graph_writes_at_location trace rf co sc write located found byte value).mp actualWrite
    exact ⟨located,localByte,rfl,resolved,
      (SequentialTrace.writes_at_location trace write located found localByte value
        (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)).mp actual⟩

/-- A real store whose global index lies inside an actual snapshot's
event block is exactly a local store of that snapshot,with its checked
allocation mapping. This is not a causality or last-writer assumption. -/
theorem graph_write_in_snapshot (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final) (noncollapsing : plan.NonCollapsing)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (snapshotFound : trace.snapshots[stage]?=some snapshot)
    (localByte byte : PhysicalByte) (resolved : plan.resolve trace stage localByte=some byte)
    (write : Nat) (value : SymbolicByte)
    (written : (plan.graph trace rf co sc).toByteGraph.writes write byte value)
    (lower : trace.offset stage≤write) (upper : write<trace.offset (stage+1)) :
    ∃ localId,(IndependentWriterWitness.baseGraph snapshot.observed).toByteGraph.writes localId localByte value := by
  obtain ⟨located,other,found,mapped,localWrite⟩:=
    graph_write_from_snapshot plan trace rf co sc write byte value written
  have bounds:=trace.located_index_bounds write located found
  have stageSame : located.stage=stage := by
    have notEarlier : stage≤located.stage := by
      by_contra earlier
      have nextBound:=trace.offset_monotone (located.stage+1) stage (by omega)
      omega
    have notLater : located.stage≤stage := by
      by_contra later
      have prevBound:=trace.offset_monotone (stage+1) located.stage (by omega)
      omega
    omega
  have locatedSnapshot:=trace.locate_snapshot write located found
  rw [stageSame] at locatedSnapshot mapped
  have sameSnapshot : located.snapshot=snapshot:=Option.some.inj (locatedSnapshot.symm.trans snapshotFound)
  have byteSame:=plan.resolve_injective noncollapsing trace stage other localByte byte mapped resolved
  let id : Nat:=located.localId.val
  change (IndependentWriterWitness.baseGraph located.snapshot.observed).toByteGraph.writes id other value at localWrite
  rw [sameSnapshot,byteSame] at localWrite
  exact ⟨id,localWrite⟩

theorem no_writes_in_snapshot (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final) (noncollapsing : plan.NonCollapsing)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (stage : Nat) (snapshot : SequentialSnapshot)
    (snapshotFound : trace.snapshots[stage]?=some snapshot)
    (localByte byte : PhysicalByte) (resolved : plan.resolve trace stage localByte=some byte)
    (noLocal : ∀ id value,¬(IndependentWriterWitness.baseGraph snapshot.observed).toByteGraph.writes id localByte value)
    (write : Nat) (value : SymbolicByte)
    (written : (plan.graph trace rf co sc).toByteGraph.writes write byte value)
    (upper : write<trace.offset (stage+1)) : write<trace.offset stage := by
  by_contra lower
  obtain ⟨id,localWrite⟩:=graph_write_in_snapshot plan trace noncollapsing rf co sc stage snapshot
    snapshotFound localByte byte resolved write value written (by omega) upper
  exact noLocal id value localWrite

#print axioms graph_write_from_snapshot
#print axioms graph_write_in_snapshot
#print axioms no_writes_in_snapshot
end PTX.Model.SequentialMemoryPlan
