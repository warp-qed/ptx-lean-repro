import Tests.Execution.TensorMapHistory.LayoutProof
import Tests.Execution.TensorMapHistory.PublicationBaseProof
import Common.Proof.Composition.SequentialTensorMapPublicationRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem descriptor_write_address (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (i : Fin 128) :
    (w.graph (.stream (history profile first second) memoryPlan)).accessesAddress
      5 (descriptorSite i).address ⟨0,i.val⟩ := by
  refine ⟨?_,(replacement oldMap).writeOperation (thread 0),descriptorAccess newMap,?_,Or.inr rfl,?_⟩
  · rw [graph_producer_layout w profile first second ⟨5,by decide⟩]
    exact descriptor_address_preserved profile first second 0 0 i
  · simp only [ExecutionGraph.memory?,actual_update_event,updateEvent,Event.memory?]
    rfl
  · exact (descriptorAccess newMap).footprint.at_mem i

theorem descriptor_read_address (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (i : Fin 128) :
    (w.graph (.stream (history profile first second) memoryPlan)).accessesAddress
      178 (descriptorSite i).address ⟨0,i.val⟩ := by
  refine ⟨?_,⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,some (descriptorAccess newMap),none⟩,
    descriptorAccess newMap,?_,Or.inl rfl,?_⟩
  · have layout:=graph_consumer_layout w profile first second ⟨9,by decide⟩
    change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 178=
      memoryPlan.layout (history profile first second) 1 (memory 1).layout at layout
    rw [layout]
    exact descriptor_address_preserved profile first second 1 1 i
  · simp only [ExecutionGraph.memory?,actual_descriptor_read_event,descriptorEvent,Event.memory?]
    rfl
  · exact (descriptorAccess newMap).footprint.at_mem i

theorem actual_directional_fences (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (i : Fin 128) :
    (w.graph (.stream (history profile first second) memoryPlan)).directionalProxyFences
      6 172 (descriptorSite i).address (descriptorSite i).address := by
  refine ⟨⟨thread 0,4,0,0⟩,⟨thread 1,2,0,0⟩,
    ⟨.generic,.tensormap,.release,some .gpu,.global 0,none⟩,
    ⟨.generic,.tensormap,.acquire,some .gpu,.global 0,some (descriptorAccess newMap).footprint⟩,
    ?_,?_,⟨rfl,rfl⟩,?_,?_,?_,?_⟩
  · simp only [ExecutionGraph.proxyFence?,actual_release_event,releaseEvent]
  · simp only [ExecutionGraph.proxyFence?,actual_acquire_event,acquireEvent]
  · exact ⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩
  · exact ⟨rfl,(descriptorAccess newMap).footprint,rfl,rfl⟩
  · exact ⟨Or.inr ⟨.gpu,rfl,rfl⟩,Or.inr ⟨.gpu,rfl,rfl⟩⟩
  · exact ⟨⟨rfl,True.intro⟩,⟨rfl,(descriptorAccess newMap).footprint.at_mem i⟩⟩

/-- Real source publication covers every byte of the same128B descriptor
in the FINAL common cause. Actual run identities, both directional fences,
their scopes/range and the real API edge are all used. No consistency,
expected Oracle,coherence selection or output value is a premise. -/
theorem actual_descriptor_publication (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (i : Fin 128) :
    w.cause (.stream (history profile first second) memoryPlan) ⟨0,i.val⟩ 5 178 := by
  have generic : (w.graph (.stream (history profile first second) memoryPlan)).memoryProxy 5 .generic := by
    refine ⟨(replacement oldMap).writeOperation (thread 0),?_,rfl⟩
    simp only [ExecutionGraph.memory?,actual_update_event,updateEvent,Event.memory?]
    rfl
  have tensormap : (w.graph (.stream (history profile first second) memoryPlan)).memoryProxy 178 .tensormap := by
    refine ⟨⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,some (descriptorAccess newMap),none⟩,?_,rfl⟩
    simp only [ExecutionGraph.memory?,actual_descriptor_read_event,descriptorEvent,Event.memory?]
    rfl
  have sameCTA : (w.graph (.stream (history profile first second) memoryPlan)).sameCTA 172 178 :=
    ⟨acquireEvent,descriptorEvent,thread 1,thread 1,actual_acquire_event w profile first second,
      actual_descriptor_read_event w profile first second,rfl,rfl,rfl⟩
  exact w.stream_tensormap_publication (history profile first second) memoryPlan ⟨0,i.val⟩
    5 6 8 169 172 178 (descriptorSite i).address (descriptorSite i).address
    (descriptor_write_address w profile first second i) (descriptor_read_address w profile first second i)
    generic tensormap (actual_directional_fences w profile first second i) sameCTA
    (w.stream_po_into_base (history profile first second) memoryPlan 5 6
      (actual_update_before_release w profile first second))
    (actual_release_before_finish w profile first second) (history_actual_api profile first second)
    (actual_start_before_acquire_base w profile first second) (Or.inl rfl)
    (actual_acquire_before_descriptor_read w profile first second)

/-- The split old-object read is a real whole128B read in this SAME history,
not the descriptor write, an initialization shortcut or an Oracle premise. -/
theorem descriptor_update_read_address (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (i : Fin 128) :
    (w.graph (.stream (history profile first second) memoryPlan)).accessesAddress
      4 (descriptorSite i).address ⟨0,i.val⟩ := by
  refine ⟨?_,(replacement oldMap).readOperation (thread 0),descriptorAccess oldMap,?_,Or.inl rfl,?_⟩
  · rw [graph_producer_layout w profile first second ⟨4,by decide⟩]
    exact descriptor_address_preserved profile first second 0 0 i
  · simp only [ExecutionGraph.memory?,actual_update_read_event,updateReadEvent,Event.memory?]
    rfl
  · exact (descriptorAccess oldMap).footprint.at_mem i

/-- Every actual old-descriptor byte rejects the later write source under
original CandidateConstraints and their original applicability guard. All
source, address and payload endpoints are derived from the actual program.
This does not assume or prove that every complete candidate is noMixed. -/
theorem actual_update_rejects_later_write (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64)
    (accepted : CandidateConstraints (.stream (history profile first second) memoryPlan) w)
    (applicable : (w.graph (.stream (history profile first second) memoryPlan)).toByteGraph.noMixedSizeRace
      (w.graph (.stream (history profile first second) memoryPlan)).po
      (w.cause (.stream (history profile first second) memoryPlan))) (i : Fin 128) :
    ¬w.rf ⟨0,i.val⟩ (.event 5) 4 := by
  have readByte : (w.graph (.stream (history profile first second) memoryPlan)).toByteGraph.reads
      4 ⟨0,i.val⟩ (.tensorMapFragment oldMap i) := by
    refine ⟨(replacement oldMap).readOperation (thread 0),?_,descriptorAccess oldMap,rfl,?_⟩
    · change (w.graph (.stream (history profile first second) memoryPlan)).memory? 4=_
      simp only [ExecutionGraph.memory?,actual_update_read_event,updateReadEvent,Event.memory?]
      rfl
    · refine ⟨(descriptorSite i).address,(descriptorAccess oldMap).atAddress_byteAt i,?_⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 4
        (descriptorSite i).address=some ⟨0,i.val⟩
      rw [graph_producer_layout w profile first second ⟨4,by decide⟩]
      exact descriptor_address_preserved profile first second 0 0 i
  have writeByte : (w.graph (.stream (history profile first second) memoryPlan)).toByteGraph.writes
      5 ⟨0,i.val⟩ (.tensorMapFragment newMap i) := by
    refine ⟨(replacement oldMap).writeOperation (thread 0),?_,descriptorAccess newMap,rfl,?_⟩
    · change (w.graph (.stream (history profile first second) memoryPlan)).memory? 5=_
      simp only [ExecutionGraph.memory?,actual_update_event,updateEvent,Event.memory?]
      rfl
    · refine ⟨(descriptorSite i).address,(descriptorAccess newMap).atAddress_byteAt i,?_⟩
      change (w.graph (.stream (history profile first second) memoryPlan)).layoutAt 5
        (descriptorSite i).address=some ⟨0,i.val⟩
      rw [graph_producer_layout w profile first second ⟨5,by decide⟩]
      exact descriptor_address_preserved profile first second 0 0 i
  exact MachineState.replacement_facets_reject_later_write _ w accepted applicable
    (replacement oldMap) (thread 0) 3 4 5
    (actual_update_read_event w profile first second) (actual_update_event w profile first second)
    (descriptorSite i).address ⟨0,i.val⟩
    (descriptor_update_read_address w profile first second i) (descriptor_write_address w profile first second i)
    ⟨_,readByte⟩ ⟨_,writeByte⟩

#print axioms actual_update_rejects_later_write
#print axioms descriptor_write_address
#print axioms actual_directional_fences
#print axioms actual_descriptor_publication
end PTX.Model.Tests.TensorMapHistory
