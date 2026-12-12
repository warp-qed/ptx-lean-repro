import Tests.Execution.TensorMapHistory.ArbitraryGlobalRaceRegimeProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Every actual written physical byte is in the descriptor allocation or
this consumer's shared allocation. This exhausts real interpreter sources,
event-local layouts and actual allocation realization. -/
theorem actual_write_allocation (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value) :
    byte.allocation=0 ∨ byte.allocation=6 := by
  have originalWriting:=writing
  obtain ⟨operation,found,access,facet,address,payload,mapped⟩:=writing
  change (witness.graph (.stream trace memoryPlan)).memory? id=some operation at found
  have inside : access.footprint.contains address := by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at payload
  have eventData : ∃ event,(witness.graph (.stream trace memoryPlan)).event? id=some event ∧ event.memory?=some operation:=
    Option.bind_eq_some_iff.mp found
  obtain ⟨event,lookup,kind⟩:=eventData
  rcases complete_trace_write_source profile trace complete event operation access (List.mem_of_getElem? lookup) kind facet with
      ⟨old,_,footprint⟩ | shared
  · have same:=accepted_stream_global_write_is_five profile trace complete memoryPlan witness constraints id operation access found facet 0
      (by rw [footprint];rfl)
    subst id
    obtain ⟨actualOld,_,updated,_,layout⟩:=complete_trace_producer_facets profile trace complete witness
    obtain ⟨i,equal,_⟩:=descriptor_update_byte_source profile trace witness actualOld updated layout byte value originalWriting
    exact Or.inl (congrArg PhysicalByte.allocation equal)
  · have actualSpace:=inside.1.trans shared
    obtain ⟨grid,classification⟩:=arbitrary_graph_address_class profile trace witness id address byte mapped
    rcases classification with ⟨space,_⟩ | ⟨space,_,_⟩ | ⟨space,allocation,_⟩
    · rw [actualSpace] at space
      cases space
    · rw [actualSpace] at space
      cases space
    · have owner:=MemorySpace.shared.inj (actualSpace.symm.trans space)
      have same:=congrArg (fun cta : CTAId=>cta.cluster.grid) owner
      change 1=grid at same
      subst grid
      exact Or.inr allocation

/-- The original GLOBAL noMixedSizeRace guard is derived from the SAME
actual22-field witness for ANY complete two-stage history. It is neither a
new Pre nor an acceptance clause,and no Oracle/fresh map/output is fixed. -/
theorem accepted_actual_no_mixed_size_race (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.noMixedSizeRace
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) := by
  intro first last racing
  obtain ⟨byte,race⟩:=racing
  have someWriter : ∃ id value,(witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value := by
    rcases race.1.2.2 with ⟨⟨value,write⟩,_⟩ | ⟨_,⟨value,write⟩⟩
    · exact ⟨first,value,write⟩
    · exact ⟨last,value,write⟩
  obtain ⟨id,value,writing⟩:=someWriter
  rcases actual_write_allocation profile trace complete witness constraints id byte value writing with descriptor | shared
  · exact actual_descriptor_races_uniform profile trace complete witness constraints first last byte descriptor race
  · exact actual_shared_races_uniform profile trace complete witness constraints first last byte shared race

/-- Original input image plus original Consistent/Complete now suffices for
old/new descriptor freshness UNCONDITIONALLY. The formerly conditional
memory-law guard is discharged above,not moved into the Kernel contract. -/
theorem consistent_initialized_descriptor_reads_unconditional (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace memoryPlan)) :
    ∃ witness,CandidateConstraints (.stream trace memoryPlan) witness ∧
      (witness.graph (.stream trace memoryPlan)).toByteGraph.noMixedSizeRace
        (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) ∧
      (witness.graph (.stream trace memoryPlan)).event? 4=
        some ⟨.program ⟨thread 0,3,0,0⟩,.memory ((replacement oldMap).readOperation (thread 0))⟩ ∧
      (witness.graph (.stream trace memoryPlan)).event? 5=
        some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement oldMap).writeOperation (thread 0))⟩ ∧
      (witness.graph (.stream trace memoryPlan)).event? (trace.offset 1+9)=some (consumerDescriptorEvent newMap) := by
  obtain ⟨witness,constraints⟩:=consistent.2
  have applicable:=accepted_actual_no_mixed_size_race profile trace complete witness constraints
  have producer:=accepted_initialized_producer_maps profile first second trace complete witness constraints applicable
  have consumer:=accepted_initialized_consumer_map profile first second trace complete witness constraints applicable
  exact ⟨witness,constraints,applicable,producer.1,producer.2,consumer⟩

#print axioms actual_write_allocation
#print axioms accepted_actual_no_mixed_size_race
#print axioms consistent_initialized_descriptor_reads_unconditional
end PTX.Model.Tests.TensorMapHistory
