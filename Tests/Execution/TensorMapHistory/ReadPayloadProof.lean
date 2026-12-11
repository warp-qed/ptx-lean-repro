import Tests.Execution.TensorMapHistory.ReadSourceFactProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem actual_history_length (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).events.length=350 := by
  rw [actual_history_events]
  simp only [List.length_append,producer_core_length,consumer_core_length,
    producer_observers_length,consumer_observers_length]

theorem actual_observer_physical (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (event : Event SymbolicByte)
    (found : (w.graph (.stream (history profile first second) memoryPlan)).event? id=some event)
    (site : GlobalObservationSite) (member : site∈globalSites) (byte : PhysicalByte) (value : SymbolicByte)
    (physical : (MemoryAccess.mk (singletonFootprint site.address)
      (fun _=>proposedOutput first second site.physical)).atPhysical
      ((w.graph (.stream (history profile first second) memoryPlan)).layoutAt id) byte value) :
    byte=site.physical ∧ value=proposedOutput first second site.physical := by
  have bound:=(List.getElem?_eq_some_iff.mp found).1
  rw [actual_history_length] at bound
  by_cases producer : id<169
  · rw [graph_producer_layout w profile first second ⟨id,producer⟩] at physical
    exact (observer_physical_iff profile first second 0 0 site member _ byte value).mp physical
  · have layout:=graph_consumer_layout w profile first second ⟨id-169,by omega⟩
    change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt (169+(id-169))=_ at layout
    have index : 169+(id-169)=id:=by omega
    rw [index] at layout
    rw [layout] at physical
    exact (observer_physical_iff profile first second 1 1 site member _ byte value).mp physical

theorem history_read_payload (profile : MachineProfile) (first second : BitVec 64)
    (read : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (baseGraph profile first second).toByteGraph.reads read byte value) :
    SourceFact profile first second read byte value := by
  let w:=rawWitness profile first second
  obtain ⟨op,selected,access,facet,physical⟩:=reading
  change (w.graph (.stream (history profile first second) memoryPlan)).memory? read=some op at selected
  have projected : ((w.graph (.stream (history profile first second) memoryPlan)).memory? read).bind
      (fun operation=>operation.read)=some access:=by rw [selected];exact facet
  change access.atPhysical ((w.graph (.stream (history profile first second) memoryPlan)).layoutAt read) byte value at physical
  rcases actual_read_facet w profile first second read access projected with core | observed
  · rcases core with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have layout:=graph_producer_layout w profile first second ⟨2,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 2=_ at layout
      rw [layout] at physical
      obtain ⟨i,rfl,rfl⟩:=(parameter_physical_iff profile first second ⟨0,by decide⟩ ⟨0,by decide⟩ byte value).mp physical
      exact parameter_source_fact profile first second 2 ⟨0,by decide⟩ ⟨0,by decide⟩ i
    · have layout:=graph_producer_layout w profile first second ⟨3,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 3=_ at layout
      rw [layout] at physical
      obtain ⟨i,rfl,rfl⟩:=(parameter_physical_iff profile first second ⟨0,by decide⟩ ⟨1,by decide⟩ byte value).mp physical
      exact parameter_source_fact profile first second 3 ⟨0,by decide⟩ ⟨1,by decide⟩ i
    · have layout:=graph_producer_layout w profile first second ⟨4,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 4=_ at layout
      rw [layout] at physical
      obtain ⟨i,rfl,rfl⟩:=(descriptor_physical_iff profile first second 0 0 oldMap byte value).mp physical
      exact old_descriptor_source_fact profile first second i
    · have layout:=graph_consumer_layout w profile first second ⟨2,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 171=_ at layout
      rw [layout] at physical
      obtain ⟨i,rfl,rfl⟩:=(parameter_physical_iff profile first second ⟨1,by decide⟩ ⟨0,by decide⟩ byte value).mp physical
      exact parameter_source_fact profile first second 171 ⟨1,by decide⟩ ⟨0,by decide⟩ i
    · have layout:=graph_consumer_layout w profile first second ⟨9,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 178=_ at layout
      rw [layout] at physical
      obtain ⟨i,rfl,rfl⟩:=(descriptor_physical_iff profile first second 1 1 newMap byte value).mp physical
      exact new_descriptor_source_fact profile first second 178 (by decide) i
    · have layout:=graph_consumer_layout w profile first second ⟨10,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 179=_ at layout
      rw [layout] at physical
      obtain ⟨i,rfl,rfl⟩:=(source_physical_iff profile first second ⟨0,by decide⟩ first byte value).mp physical
      exact tensor_source_fact profile first second 179 ⟨0,by decide⟩ i
    · have layout:=graph_consumer_layout w profile first second ⟨12,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 181=_ at layout
      rw [layout] at physical
      obtain ⟨i,rfl,rfl⟩:=(source_physical_iff profile first second ⟨1,by decide⟩ second byte value).mp physical
      exact tensor_source_fact profile first second 181 ⟨1,by decide⟩ i
    · have layout:=graph_consumer_layout w profile first second ⟨16,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 185=_ at layout
      rw [layout] at physical
      obtain ⟨i,rfl,rfl⟩:=(shared_physical_iff profile first second ⟨0,by decide⟩ first byte value).mp physical
      exact shared_source_fact profile first second 185 ⟨0,by decide⟩ (by decide) i
    · have layout:=graph_consumer_layout w profile first second ⟨17,by decide⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 186=_ at layout
      rw [layout] at physical
      obtain ⟨i,rfl,rfl⟩:=(shared_physical_iff profile first second ⟨1,by decide⟩ second byte value).mp physical
      exact shared_source_fact profile first second 186 ⟨1,by decide⟩ (by decide) i
  · obtain ⟨site,member,lower,rfl⟩:=observed
    cases found : (w.graph (.stream (history profile first second) memoryPlan)).event? read with
    | none=>simp [ExecutionGraph.memory?,found] at selected
    | some event=>
      obtain ⟨rfl,rfl⟩:=actual_observer_physical w profile first second read event found site member byte value physical
      exact observer_source_fact profile first second read (by omega) site member

/-- The source construction now has facts about EVERY actual byte read,
including fixed host parameters and both full Observer domains. -/
theorem history_forward_writer_evidence (profile : MachineProfile) (first second : BitVec 64) :
    ForwardSingleWriter.Evidence (baseGraph profile first second).toByteGraph :=
  ⟨history_single_writer profile first second,history_read_payload profile first second⟩

#print axioms history_forward_writer_evidence
end PTX.Model.Tests.TensorMapHistory
