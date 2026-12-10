import Common.Proof.Composition.SequentialCutOrderRules

namespace PTX.Model.SequentialMemoryPlan
set_option autoImplicit false
variable {stages : List SequentialStage} {initial final : InitialMemory}

/-- Every read of the realized common graph retains an actual read of the
actual source snapshot with the same byte payload and explicit allocation map. -/
theorem graph_read_from_snapshot (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (plan.graph trace rf co sc).toByteGraph.reads read byte value) :
    ∃ located localByte,trace.locate read=some located ∧
      plan.resolve trace located.stage localByte=some byte ∧
      (IndependentWriterWitness.baseGraph located.snapshot.observed).toByteGraph.reads
        located.localId.val localByte value := by
  have actualRead:=reading
  obtain ⟨operation,record,_⟩:=reading
  change (plan.graph trace rf co sc).memory? read=some operation at record
  rw [plan.graph_memory] at record
  cases found : trace.locate read with
  | none=>simp [found] at record
  | some located=>
    obtain ⟨localByte,resolved,actual⟩:=
      (plan.graph_reads_at_location trace rf co sc read located found byte value).mp actualRead
    exact ⟨located,localByte,rfl,resolved,
      (SequentialTrace.reads_at_location trace read located found localByte value
        (fun _ _ _=>False) (fun _ _ _=>False) (fun _ _=>False)).mp actual⟩

/-- An actual local writer lifts to an actual shared writer BEFORE this
read. The remaining case is explicitly the source snapshot's initial image;
it must still be justified against the shared history's root or older writes. -/
theorem graph_payload_from_snapshot (plan : SequentialMemoryPlan)
    (trace : SequentialTrace stages initial final)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (evidence : ∀ snapshot∈trace.snapshots,IndependentWriterWitness.Evidence snapshot.observed)
    (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (plan.graph trace rf co sc).toByteGraph.reads read byte value) :
    (∃ located localByte,trace.locate read=some located ∧
      plan.resolve trace located.stage localByte=some byte ∧
      value=located.snapshot.kernel.initial localByte ∧
      ∀ write written,¬(IndependentWriterWitness.baseGraph located.snapshot.observed).toByteGraph.writes
        write localByte written) ∨
    ∃ write,write<read ∧ (plan.graph trace rf co sc).toByteGraph.writes write byte value := by
  obtain ⟨located,localByte,found,resolved,localRead⟩:=
    graph_read_from_snapshot plan trace rf co sc read byte value reading
  have snapshotFound:=trace.locate_snapshot read located found
  have member : located.snapshot∈trace.snapshots:=List.mem_iff_getElem?.mpr ⟨located.stage,snapshotFound⟩
  have facts:=evidence located.snapshot member
  rcases facts.payload located.localId.val localByte value localRead with initialValue | ⟨write,written⟩
  · exact Or.inl ⟨located,localByte,found,resolved,initialValue⟩
  · have bound : write<located.snapshot.events.length := by
      obtain ⟨operation,record,_⟩:=written
      change (IndependentWriterWitness.baseGraph located.snapshot.observed).memory? write=some operation at record
      by_contra outside
      have absent : (IndependentWriterWitness.baseGraph located.snapshot.observed).event? write=none := by
        change located.snapshot.events[write]?=none
        exact List.getElem?_eq_none_iff.mpr (by omega)
      simp only [ExecutionGraph.memory?,absent,Option.bind_none] at record
      cases record
    have localOrder:=facts.writeBeforeRead write located.localId.val localByte value value written localRead
    have globalWritten : (plan.graph trace rf co sc).toByteGraph.writes
        (trace.offset located.stage+write) byte value :=
      (plan.graph_source_at_stage trace rf co sc located.stage located.snapshot snapshotFound
        ⟨write,bound⟩ byte value).mpr ⟨localByte,resolved,written⟩
    have index:=trace.locate_eventIndex read located found
    change trace.offset located.stage+located.localId.val=read at index
    exact Or.inr ⟨trace.offset located.stage+write,by omega,globalWritten⟩

#print axioms graph_read_from_snapshot
#print axioms graph_payload_from_snapshot
end PTX.Model.SequentialMemoryPlan
