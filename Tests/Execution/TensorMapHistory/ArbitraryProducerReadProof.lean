import Tests.Execution.TensorMapHistory.ArbitraryProducerEventProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Descriptor reads are untainted in ANY complete accepted history.
The only physical writer is event5;the read/write pair is internally morally
strong,and two distinct racing descriptor writers cannot be manufactured. -/
theorem accepted_producer_read_untainted (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (byte : PhysicalByte) (descriptor : byte.allocation=0) :
    ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.tainted
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) 4 byte := by
  have unique (id : Nat) (value : SymbolicByte)
      (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value) : id=5 :=
    accepted_descriptor_writer_is_five profile trace complete witness constraints id byte value writing descriptor
  rintro (⟨write,value,writing,racing,_⟩ | ⟨write,other,value,otherValue,writing,otherWriting,racing,_⟩)
  · have same:=unique write value writing
    subst write
    obtain ⟨_,_,_,_,weak⟩:=racing
    exact weak (complete_trace_producer_facets_strong profile trace complete witness)
  · have same:=unique write value writing
    have otherSame:=unique other otherValue otherWriting
    subst write;subst other
    obtain ⟨_,conflict,_⟩:=racing
    exact conflict.1 rfl

#print axioms accepted_producer_read_untainted
/-- Under the ORIGINAL global applicability guard,the unknown old object
is read from the stream's one incoming W0 on every descriptor byte. Physical
source uniqueness,untaint and later-write exclusion are all derived above.
The guard is not promoted to a Kernel Pre or an extra acceptance constraint. -/
theorem accepted_producer_reads_initial (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.noMixedSizeRace
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) →
    ∃ old,(witness.graph (.stream trace memoryPlan)).event? 4=
      some ⟨.program ⟨thread 0,3,0,0⟩,.memory ((replacement old).readOperation (thread 0))⟩ ∧
      (witness.graph (.stream trace memoryPlan)).event? 5=
      some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ ∧
      ∀ i : Fin 128,incoming ⟨0,i.val⟩=.tensorMapFragment old i := by
  intro applicable
  obtain ⟨old,reading,writing,readLayout,writeLayout⟩:=complete_trace_producer_facets profile trace complete witness
  refine ⟨old,reading,writing,?_⟩
  intro i
  have mapped : memoryPlan.layout trace 0 (memory 0).layout (descriptorSite i).address=some ⟨0,i.val⟩ := by
    unfold SequentialMemoryPlan.layout
    rw [descriptor_site_resolved]
    exact arbitrary_persistent_resolution trace 0 ⟨0,i.val⟩ (by change 0<3;decide)
  have actualRead : (witness.graph (.stream trace memoryPlan)).memory? 4=
      some ((replacement old).readOperation (thread 0)) := by
    simp only [ExecutionGraph.memory?,reading,Option.bind_some,Event.memory?]
  have actualWrite : (witness.graph (.stream trace memoryPlan)).memory? 5=
      some ((replacement old).writeOperation (thread 0)) := by
    simp only [ExecutionGraph.memory?,writing,Option.bind_some,Event.memory?]
  have readMap : (witness.graph (.stream trace memoryPlan)).layoutAt 4 (descriptorSite i).address=some ⟨0,i.val⟩ := by
    rw [readLayout];exact mapped
  have writeMap : (witness.graph (.stream trace memoryPlan)).layoutAt 5 (descriptorSite i).address=some ⟨0,i.val⟩ := by
    rw [writeLayout];exact mapped
  have readByte : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads 4 ⟨0,i.val⟩ (.tensorMapFragment old i) :=
    ⟨(replacement old).readOperation (thread 0),actualRead,descriptorAccess old,rfl,
      (descriptorSite i).address,(descriptorAccess old).atAddress_byteAt i,readMap⟩
  have writeByte : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes 5 ⟨0,i.val⟩
      (.tensorMapFragment {old with base:=1024} i) :=
    ⟨(replacement old).writeOperation (thread 0),actualWrite,descriptorAccess {old with base:=1024},rfl,
      (descriptorSite i).address,(descriptorAccess {old with base:=1024}).atAddress_byteAt i,writeMap⟩
  have readCover : (witness.graph (.stream trace memoryPlan)).accessesAddress 4 (descriptorSite i).address ⟨0,i.val⟩ :=
    ⟨readMap,(replacement old).readOperation (thread 0),descriptorAccess old,actualRead,
      Or.inl rfl,(descriptorAccess old).footprint.at_mem i⟩
  have writeCover : (witness.graph (.stream trace memoryPlan)).accessesAddress 5 (descriptorSite i).address ⟨0,i.val⟩ :=
    ⟨writeMap,(replacement old).writeOperation (thread 0),descriptorAccess {old with base:=1024},actualWrite,
      Or.inr rfl,(descriptorAccess {old with base:=1024}).footprint.at_mem i⟩
  have untainted:=accepted_producer_read_untainted profile trace complete witness constraints ⟨0,i.val⟩ rfl
  have laws:=constraints.enabled_memory_laws applicable
  obtain ⟨source,existsSource,selected,_⟩:=laws.sources 4 ⟨0,i.val⟩ ⟨_,readByte⟩ untainted
  cases source with
  | initial=>
    have value:=laws.values 4 ⟨0,i.val⟩ .initial (.tensorMapFragment old i) readByte untainted selected
    change memoryPlan.initialImage trace ⟨0,i.val⟩=.tensorMapFragment old i at value
    rw [arbitrary_persistent_W0 trace ⟨0,i.val⟩ (by change 0<3;decide)] at value
    exact value
  | event id=>
    obtain ⟨value,sourceWrite⟩:=existsSource
    have same:=accepted_descriptor_writer_is_five profile trace complete witness constraints id ⟨0,i.val⟩ value sourceWrite rfl
    subst id
    exact False.elim ((MachineState.replacement_facets_reject_later_write (.stream trace memoryPlan)
      witness constraints applicable (replacement old) (thread 0) 3 4 5 reading writing
      (descriptorSite i).address ⟨0,i.val⟩ readCover writeCover ⟨_,readByte⟩ ⟨_,writeByte⟩) selected)

/-- Original initialized stream input recovers the actual producer's old
and updated maps for every accepted complete history in the enabled regime.
This is conditional on deriving global noMixed;it is NOT a proof of that guard. -/
theorem accepted_initialized_producer_maps (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.noMixedSizeRace
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) →
    (witness.graph (.stream trace memoryPlan)).event? 4=
      some ⟨.program ⟨thread 0,3,0,0⟩,.memory ((replacement oldMap).readOperation (thread 0))⟩ ∧
      (witness.graph (.stream trace memoryPlan)).event? 5=
      some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement oldMap).writeOperation (thread 0))⟩ := by
  intro applicable
  obtain ⟨old,reading,writing,values⟩:=accepted_producer_reads_initial profile trace complete witness constraints applicable
  have value:=values ⟨0,by decide⟩
  have equal : oldMap=old := by
    change SymbolicByte.tensorMapFragment oldMap ⟨0,by decide⟩=SymbolicByte.tensorMapFragment old ⟨0,by decide⟩ at value
    exact (SymbolicByte.tensorMapFragment.inj value).1
  subst old
  exact ⟨reading,writing⟩

#print axioms accepted_producer_reads_initial
#print axioms accepted_initialized_producer_maps
end PTX.Model.Tests.TensorMapHistory
