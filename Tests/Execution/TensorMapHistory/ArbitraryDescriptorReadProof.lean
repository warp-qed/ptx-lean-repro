import Tests.Execution.TensorMapHistory.ArbitraryProducerReadProof
import Tests.Execution.TensorMapHistory.ArbitraryPublicationProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Exact physical byte and payload of a real descriptor update. The
current launch layout and actual plan retain the same byte index. -/
theorem descriptor_update_byte_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (old : TensorMap2D)
    (event : (witness.graph (.stream trace memoryPlan)).event? 5=
      some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩)
    (layout : (witness.graph (.stream trace memoryPlan)).layoutAt 5=memoryPlan.layout trace 0 (memory 0).layout)
    (byte : PhysicalByte) (value : SymbolicByte)
    (written : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes 5 byte value) :
    ∃ i : Fin 128,byte=⟨0,i.val⟩ ∧ value=.tensorMapFragment {old with base:=1024} i := by
  obtain ⟨operation,found,access,facet,physical⟩:=written
  have actual : (witness.graph (.stream trace memoryPlan)).memory? 5=
      some ((replacement old).writeOperation (thread 0)) := by
    simp only [ExecutionGraph.memory?,event,Option.bind_some,Event.memory?]
  have same:=Option.some.inj (found.symm.trans actual)
  subst operation
  have sameAccess : access=descriptorAccess {old with base:=1024}:=(Option.some.inj facet).symm
  subst access
  obtain ⟨i,mapped,payload⟩:=(MemoryAccess.atPhysical_iff_index _ _ byte value).mp physical
  change Fin 128 at i
  change (witness.graph (.stream trace memoryPlan)).layoutAt 5 (descriptorSite i).address=some byte at mapped
  rw [layout] at mapped
  have expected : memoryPlan.layout trace 0 (memory 0).layout (descriptorSite i).address=some ⟨0,i.val⟩ := by
    unfold SequentialMemoryPlan.layout
    rw [descriptor_site_resolved 0 i]
    exact arbitrary_persistent_resolution trace 0 ⟨0,i.val⟩ (by change 0<3;decide)
  exact ⟨i,Option.some.inj (mapped.symm.trans expected),payload.symm⟩

/-- Explicit ranged publication eliminates uniform read/write taint for
ANY real consumer map. Competing writes are excluded by actual physical
source identity,not by a globally assumed noMixed or expected Oracle. -/
theorem accepted_consumer_descriptor_untainted (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (byte : PhysicalByte) (descriptor : byte.allocation=0) :
    ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.tainted
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan))
      (trace.offset 1+9) byte := by
  obtain ⟨map,consumerData,_⟩:=complete_trace_consumer_prefix profile trace complete witness
  obtain ⟨old,_,producerWrite,_,writeLayout⟩:=complete_trace_producer_facets profile trace complete witness
  have unique (id : Nat) (value : SymbolicByte)
      (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value) : id=5 :=
    accepted_descriptor_writer_is_five profile trace complete witness constraints id byte value writing descriptor
  have readonly (otherByte : PhysicalByte) (value : SymbolicByte) :
      ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.writes (trace.offset 1+9) otherByte value := by
    rintro ⟨operation,found,access,facet,_⟩
    have actual : (witness.graph (.stream trace memoryPlan)).memory? (trace.offset 1+9)=
        some ⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,some (descriptorAccess map),none⟩ := by
      simp only [ExecutionGraph.memory?,consumerData.descriptorRead,Option.bind_some,consumerDescriptorEvent,Event.memory?]
    have same:=Option.some.inj (found.symm.trans actual)
    subst operation
    cases facet
  rintro (⟨write,value,writing,racing,_⟩ | ⟨write,other,value,otherValue,writing,otherWriting,racing,_⟩)
  · have same:=unique write value writing
    subst write
    obtain ⟨raceByte,conflict,_,backward,_⟩:=racing
    rcases conflict.2.2 with ⟨⟨value,readWrite⟩,_⟩ | ⟨_,⟨value,writeByte⟩⟩
    · exact readonly raceByte value readWrite
    · obtain ⟨i,equal,_⟩:=descriptor_update_byte_source profile trace witness old producerWrite writeLayout raceByte value writeByte
      rw [equal] at backward
      exact backward (arbitrary_descriptor_publication profile trace complete witness i)
  · have same:=unique write value writing
    have otherSame:=unique other otherValue otherWriting
    subst write;subst other
    obtain ⟨_,conflict,_⟩:=racing
    exact conflict.1 rfl

/-- ANY accepted complete consumer reads the updated map in the original
noMixed regime. This derives source exclusion and value agreement in the SAME
history;it does not assume freshness or assert that global noMixed is proved. -/
theorem accepted_initialized_consumer_map (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.noMixedSizeRace
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) →
    (witness.graph (.stream trace memoryPlan)).event? (trace.offset 1+9)=some (consumerDescriptorEvent newMap) := by
  intro applicable
  obtain ⟨map,consumerData,_⟩:=complete_trace_consumer_prefix profile trace complete witness
  obtain ⟨_,producerWrite⟩:=accepted_initialized_producer_maps profile first second trace complete witness constraints applicable
  obtain ⟨_,_,_,_,writeLayout⟩:=complete_trace_producer_facets profile trace complete witness
  let i : Fin 128:=⟨0,by decide⟩
  have mapped (stage grid : Nat) : memoryPlan.layout trace stage (memory grid).layout (descriptorSite i).address=some ⟨0,i.val⟩ := by
    unfold SequentialMemoryPlan.layout
    rw [descriptor_site_resolved]
    exact arbitrary_persistent_resolution trace stage ⟨0,i.val⟩ (by change 0<3;decide)
  have actualRead : (witness.graph (.stream trace memoryPlan)).memory? (trace.offset 1+9)=
      some ⟨.gpuThread (thread 1),.load,⟨.weak,none,.tensormap⟩,some (descriptorAccess map),none⟩ := by
    simp only [ExecutionGraph.memory?,consumerData.descriptorRead,Option.bind_some,consumerDescriptorEvent,Event.memory?]
  have readByte : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads
      (trace.offset 1+9) ⟨0,i.val⟩ (.tensorMapFragment map i) := by
    refine ⟨_,actualRead,descriptorAccess map,rfl,(descriptorSite i).address,
      (descriptorAccess map).atAddress_byteAt i,?_⟩
    change (witness.graph (.stream trace memoryPlan)).layoutAt (trace.offset 1+9) (descriptorSite i).address=some ⟨0,i.val⟩
    rw [consumerData.readLayout];exact mapped 1 1
  have actualWrite : (witness.graph (.stream trace memoryPlan)).memory? 5=
      some ((replacement oldMap).writeOperation (thread 0)) := by
    simp only [ExecutionGraph.memory?,producerWrite,Option.bind_some,Event.memory?]
  have writeByte : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes
      5 ⟨0,i.val⟩ (.tensorMapFragment newMap i) := by
    refine ⟨_,actualWrite,descriptorAccess newMap,rfl,(descriptorSite i).address,
      (descriptorAccess newMap).atAddress_byteAt i,?_⟩
    change (witness.graph (.stream trace memoryPlan)).layoutAt 5 (descriptorSite i).address=some ⟨0,i.val⟩
    rw [writeLayout];exact mapped 0 0
  have untainted:=accepted_consumer_descriptor_untainted profile trace complete witness constraints ⟨0,i.val⟩ rfl
  have laws:=constraints.enabled_memory_laws applicable
  obtain ⟨source,existsSource,selected,_⟩:=laws.sources (trace.offset 1+9) ⟨0,i.val⟩ ⟨_,readByte⟩ untainted
  have equal : map=newMap := by
    cases source with
    | initial=>
      have excluded:=laws.writeBeforeRead 5 (trace.offset 1+9) ⟨0,i.val⟩ .initial
        (.tensorMapFragment newMap i) writeByte ⟨_,readByte⟩
        (arbitrary_descriptor_publication profile trace complete witness i)
        (laws.coherenceStructure.2.2.2 ⟨0,i.val⟩ 5 (.tensorMapFragment newMap i) writeByte)
      exact False.elim (excluded selected)
    | event id=>
      obtain ⟨value,sourceWrite⟩:=existsSource
      have same:=accepted_descriptor_writer_is_five profile trace complete witness constraints id ⟨0,i.val⟩ value sourceWrite rfl
      subst id
      have value:=laws.values (trace.offset 1+9) ⟨0,i.val⟩ (.event 5) (.tensorMapFragment map i)
        readByte untainted selected
      obtain ⟨j,index,payload⟩:=descriptor_update_byte_source profile trace witness oldMap producerWrite writeLayout
        ⟨0,i.val⟩ (.tensorMapFragment map i) value
      have indices : i=j:=Fin.ext (congrArg PhysicalByte.offset index)
      subst j
      exact (SymbolicByte.tensorMapFragment.inj payload).1
  subst map
  exact consumerData.descriptorRead

#print axioms descriptor_update_byte_source
#print axioms accepted_consumer_descriptor_untainted
#print axioms accepted_initialized_consumer_map
/-- The public Consistent API retains ONE original22-field witness for
both untaint conclusions and conditional old/new descriptor values. The
original global guard stays inside the conclusion,never in the launch Pre. -/
theorem consistent_initialized_descriptor_reads (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace memoryPlan)) :
    ∃ witness,CandidateConstraints (.stream trace memoryPlan) witness ∧
      (∀ i : Fin 128,
        ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.tainted
          (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) 4 ⟨0,i.val⟩) ∧
      (∀ i : Fin 128,
        ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.tainted
          (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) (trace.offset 1+9) ⟨0,i.val⟩) ∧
      ((witness.graph (.stream trace memoryPlan)).toByteGraph.noMixedSizeRace
          (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) →
        (witness.graph (.stream trace memoryPlan)).event? 4=
          some ⟨.program ⟨thread 0,3,0,0⟩,.memory ((replacement oldMap).readOperation (thread 0))⟩ ∧
        (witness.graph (.stream trace memoryPlan)).event? 5=
          some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement oldMap).writeOperation (thread 0))⟩ ∧
        (witness.graph (.stream trace memoryPlan)).event? (trace.offset 1+9)=some (consumerDescriptorEvent newMap)) := by
  obtain ⟨witness,constraints⟩:=consistent.2
  refine ⟨witness,constraints,?_,?_,?_⟩
  · intro i;exact accepted_producer_read_untainted profile trace complete witness constraints ⟨0,i.val⟩ rfl
  · intro i;exact accepted_consumer_descriptor_untainted profile trace complete witness constraints ⟨0,i.val⟩ rfl
  · intro applicable
    have producer:=accepted_initialized_producer_maps profile first second trace complete witness constraints applicable
    exact ⟨producer.1,producer.2,accepted_initialized_consumer_map profile first second trace complete witness constraints applicable⟩

#print axioms consistent_initialized_descriptor_reads
end PTX.Model.Tests.TensorMapHistory
