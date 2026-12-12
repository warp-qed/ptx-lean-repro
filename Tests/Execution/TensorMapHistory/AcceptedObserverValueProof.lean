import Tests.Execution.TensorMapHistory.ConsumerRegisterCorrectnessProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual global observations are read-only and comparable to all actual
global writers by their real API/completion cause. Their full taint cases
are excluded without assuming a selected Observer payload. -/
theorem accepted_actual_observer_untainted (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (read : Nat) (grid : Fin 2) (site : GlobalObservationSite) (value : SymbolicByte)
    (globalSite : ∃ device,site.address.space=.global device)
    (actual : (witness.graph (.stream trace memoryPlan)).event? read=some (observerEvent (geometry grid.val).launch site value))
    (byte : PhysicalByte) (persistent : byte.allocation<3) :
    ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.tainted
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) read byte := by
  let operation : MemoryOperation SymbolicByte:=
    ⟨.observer (geometry grid.val).launch,.load,⟨.relaxed,some .sys,.generic⟩,
      some ⟨singletonFootprint site.address,fun _=>value⟩,none⟩
  have known : (witness.graph (.stream trace memoryPlan)).memory? read=some operation := by
    simp only [operation,ExecutionGraph.memory?,actual,Option.bind_some,observerEvent,Event.memory?]
  have readonly (otherByte : PhysicalByte) (observed : SymbolicByte) :
      ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.writes read otherByte observed := by
    rintro ⟨memory,found,access,facet,_⟩
    have same:=Option.some.inj (found.symm.trans known)
    subst memory
    cases facet
  have noRaces:=ByteGraph.readonly_no_race_of_comparable_writes
    (witness.graph (.stream trace memoryPlan)).toByteGraph (witness.graph (.stream trace memoryPlan)).po
    (witness.cause (.stream trace memoryPlan)) read readonly (by
      intro otherByte observed reading write written writing
      have originalReading:=reading
      obtain ⟨memory,found,access,facet,address,payload,mapped⟩:=reading
      have same:=Option.some.inj (found.symm.trans known)
      subst memory
      have accessSame : access=⟨singletonFootprint site.address,fun _=>value⟩:=(Option.some.inj facet).symm
      subst access
      have inside : (singletonFootprint site.address).contains address := by
        by_contra outside
        simp [MemoryAccess.atAddress,outside] at payload
      obtain ⟨device,siteGlobal⟩:=globalSite
      have addressGlobal : address.space=.global device:=inside.1.trans siteGlobal
      obtain ⟨stage,classification⟩:=arbitrary_graph_address_class profile trace witness read address otherByte mapped
      have globalByte : otherByte.allocation<3 := by
        rcases classification with ⟨_,allocation⟩ | ⟨space,_,_⟩ | ⟨space,_,_⟩
        · exact allocation
        · rw [addressGlobal] at space;cases space
        · rw [addressGlobal] at space;cases space
      have writeClass:=actual_write_allocation profile trace complete witness constraints write otherByte written writing
      have descriptor : otherByte.allocation=0 := by rcases writeClass with descriptor | shared;exact descriptor;omega
      have sameWrite:=accepted_descriptor_writer_is_five profile trace complete witness constraints write otherByte written writing descriptor
      subst write
      exact Or.inl (actual_observer_read_after_update profile trace complete witness read grid site value otherByte written observed writing originalReading actual))
  rintro (⟨write,written,writing,racing,_⟩ | ⟨write,other,written,otherValue,writing,otherWriting,racing,_⟩)
  · exact (noRaces write).1 racing
  · have writeClass:=actual_write_allocation profile trace complete witness constraints write byte written writing
    have descriptor : byte.allocation=0 := by rcases writeClass with descriptor | shared;exact descriptor;omega
    have sameWrite:=accepted_descriptor_writer_is_five profile trace complete witness constraints write byte written writing descriptor
    have sameOther:=accepted_descriptor_writer_is_five profile trace complete witness constraints other byte otherValue otherWriting descriptor
    obtain ⟨_,conflict,_⟩:=racing
    exact conflict.1 (sameWrite.trans sameOther.symm)

/-- Every real Observer descriptor byte of either actual launch is the
published newMap byte,not an arbitrary proposed observation value. -/
theorem accepted_observer_descriptor_byte (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (read : Nat) (grid : Fin 2) (site : GlobalObservationSite) (value : SymbolicByte)
    (globalSite : ∃ device,site.address.space=.global device)
    (actual : (witness.graph (.stream trace memoryPlan)).event? read=some (observerEvent (geometry grid.val).launch site value))
    (index : Fin 128)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read ⟨0,index.val⟩ value) :
    value=.tensorMapFragment newMap index := by
  have applicable:=accepted_actual_no_mixed_size_race profile trace complete witness constraints
  have laws:=constraints.enabled_memory_laws applicable
  obtain ⟨_,updated⟩:=accepted_initialized_producer_maps profile first second trace complete witness constraints applicable
  obtain ⟨_,_,_,_,layout⟩:=complete_trace_producer_facets profile trace complete witness
  have found : (witness.graph (.stream trace memoryPlan)).memory? 5=some ((replacement oldMap).writeOperation (thread 0)) := by
    simp only [ExecutionGraph.memory?,updated,Option.bind_some,Event.memory?]
  have mapped : (witness.graph (.stream trace memoryPlan)).layoutAt 5 (descriptorSite index).address=some ⟨0,index.val⟩ := by
    rw [layout]
    unfold SequentialMemoryPlan.layout
    rw [descriptor_site_resolved]
    exact arbitrary_persistent_resolution trace 0 ⟨0,index.val⟩ (by change 0<3;decide)
  have writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes 5 ⟨0,index.val⟩ (.tensorMapFragment newMap index):=
    ⟨_,found,descriptorAccess newMap,rfl,(descriptorSite index).address,(descriptorAccess newMap).atAddress_byteAt index,mapped⟩
  have cause:=actual_observer_read_after_update profile trace complete witness read grid site value ⟨0,index.val⟩ _ value writing reading actual
  have untainted:=accepted_actual_observer_untainted profile trace complete witness constraints read grid site value globalSite actual ⟨0,index.val⟩ (by change 0<3;decide)
  obtain ⟨source,existsSource,selected,_⟩:=laws.sources read ⟨0,index.val⟩ ⟨value,reading⟩ untainted
  cases source with
  | initial=>
    have excluded:=laws.writeBeforeRead 5 read ⟨0,index.val⟩ .initial _ writing ⟨value,reading⟩ cause
      (laws.coherenceStructure.2.2.2 ⟨0,index.val⟩ 5 _ writing)
    exact False.elim (excluded selected)
  | event id=>
    obtain ⟨written,sourceWrite⟩:=existsSource
    have same:=accepted_descriptor_writer_is_five profile trace complete witness constraints id ⟨0,index.val⟩ written sourceWrite rfl
    subst id
    have valueWrite:=laws.values read ⟨0,index.val⟩ (.event 5) value reading untainted selected
    obtain ⟨other,physical,payload⟩:=descriptor_update_byte_source profile trace witness oldMap updated layout ⟨0,index.val⟩ value valueWrite
    have sameIndex : index=other:=Fin.ext (congrArg PhysicalByte.offset physical)
    subst other
    exact payload

#print axioms accepted_actual_observer_untainted
#print axioms accepted_observer_descriptor_byte
end PTX.Model.Tests.TensorMapHistory
