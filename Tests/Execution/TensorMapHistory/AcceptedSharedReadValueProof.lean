import Tests.Execution.TensorMapHistory.AcceptedSharedWriteValueProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The real consumer snapshot supplies the live private allocation. -/
theorem arbitrary_consumer_shared_resolution (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final) (offset : Nat) :
    memoryPlan.resolve trace 1 ⟨6,offset⟩=some ⟨6,offset⟩ := by
  cases trace with
  | cons producer tail=>
    cases tail with
    | cons consumer remaining=>
      cases remaining
      simp [SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,memoryPlan,localAllocation,
        allocationLifetime,SequentialAllocationLifetime.activeAt,SequentialTrace.snapshots]

/-- Construct each actual shared data-write byte from the real event,
actual layout and actual allocation;not from a desired output callback. -/
theorem actual_literal_shared_store_writes (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (id : Nat) (slot : Fin 2) (word : BitVec 64)
    (actual : (witness.graph (.stream trace memoryPlan)).event? id=some
      ⟨.asynchronous (thread 1) 6 0 (2*slot.val+2),.memory
        ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess slot word)⟩⟩)
    (layout : (witness.graph (.stream trace memoryPlan)).layoutAt id=memoryPlan.layout trace 1 (memory 1).layout)
    (byte : Fin 8) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.writes id ⟨6,8*slot.val+byte.val⟩ (integerBytes 8 word byte) := by
  have found : (witness.graph (.stream trace memoryPlan)).memory? id=some
      ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess slot word)⟩ := by
    simp only [ExecutionGraph.memory?,actual,Option.bind_some,Event.memory?]
  have localMap : (memory 1).layout ((sharedAccess slot word).footprint.byteAt byte)=some ⟨6,8*slot.val+byte.val⟩:=by
    fin_cases slot <;> fin_cases byte <;> rfl
  have mapped : (witness.graph (.stream trace memoryPlan)).layoutAt id ((sharedAccess slot word).footprint.byteAt byte)=some ⟨6,8*slot.val+byte.val⟩ := by
    rw [layout]
    unfold SequentialMemoryPlan.layout
    rw [localMap]
    exact arbitrary_consumer_shared_resolution profile trace _
  exact ⟨_,found,sharedAccess slot word,rfl,(sharedAccess slot word).footprint.byteAt byte,
    (sharedAccess slot word).atAddress_byteAt byte,mapped⟩

theorem accepted_shared_tile_write (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) (slot : Fin 2) (byte : Fin 8) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.writes (trace.offset 1+(11+2*slot.val))
      ⟨6,8*slot.val+byte.val⟩ (integerBytes 8 (if slot.val=0 then first else second) byte) := by
  obtain ⟨oracle,rounds,access0,access1,_,_,_,_,_,_,_,_,embedded,_⟩:=
    accepted_consumer_data_values profile first second trace complete witness constraints
  fin_cases slot
  · have source:=embedded 10
      ⟨.asynchronous (thread 1) 6 0 2,.memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess ⟨0,by decide⟩ first)⟩⟩ rfl
    exact actual_literal_shared_store_writes profile trace witness _ ⟨0,by decide⟩ first source.1 source.2 byte
  · have source:=embedded 12
      ⟨.asynchronous (thread 1) 6 0 4,.memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess ⟨1,by decide⟩ second)⟩⟩ rfl
    exact actual_literal_shared_store_writes profile trace witness _ ⟨1,by decide⟩ second source.1 source.2 byte

/-- Read-only shared loads cannot reach persistent or another launch's
private physical bytes through the actual event-local mapping. -/
theorem actual_shared_load_byte_allocation (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (read : Nat) (access : MemoryAccess SymbolicByte)
    (actual : (witness.graph (.stream trace memoryPlan)).memory? read=some
      ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some access,none⟩)
    (shared : access.footprint.space=.shared (thread 1).cta)
    (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read byte value) : byte.allocation=6 := by
  obtain ⟨operation,found,readAccess,facet,address,payload,mapped⟩:=reading
  have same:=Option.some.inj (found.symm.trans actual)
  subst operation
  have accessSame : readAccess=access:=(Option.some.inj facet).symm
  subst readAccess
  have inside : access.footprint.contains address := by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at payload
  have actualSpace:=inside.1.trans shared
  obtain ⟨grid,classification⟩:=arbitrary_graph_address_class profile trace witness read address byte mapped
  rcases classification with ⟨space,_⟩ | ⟨space,_,_⟩ | ⟨space,allocation,_⟩
  · rw [actualSpace] at space
    cases space
  · rw [actualSpace] at space
    cases space
  · have owner:=MemorySpace.shared.inj (actualSpace.symm.trans space)
    have equal:=congrArg (fun cta : CTAId=>cta.cluster.grid) owner
    change 1=grid at equal
    subst grid
    exact allocation

/-- Actual completion cause excludes shared read/write races,and exact
physical writer identity excludes the second uniform write/write taint case. -/
theorem accepted_shared_load_untainted (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (read : Nat) (access : MemoryAccess SymbolicByte)
    (actual : (witness.graph (.stream trace memoryPlan)).memory? read=some
      ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some access,none⟩)
    (shared : access.footprint.space=.shared (thread 1).cta)
    (byte : PhysicalByte) (allocation : byte.allocation=6) :
    ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.tainted
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) read byte := by
  have readonly (otherByte : PhysicalByte) (value : SymbolicByte) :
      ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.writes read otherByte value := by
    rintro ⟨operation,found,writeAccess,facet,_⟩
    have same:=Option.some.inj (found.symm.trans actual)
    subst operation
    cases facet
  have noRaces:=ByteGraph.readonly_no_race_of_comparable_writes
    (witness.graph (.stream trace memoryPlan)).toByteGraph (witness.graph (.stream trace memoryPlan)).po
    (witness.cause (.stream trace memoryPlan)) read readonly (by
      intro otherByte observed reading write written writing
      have sameAllocation:=actual_shared_load_byte_allocation profile trace witness read access actual shared otherByte observed reading
      exact Or.inl (actual_shared_write_read_cause profile trace complete witness constraints write read otherByte written observed writing reading sameAllocation))
  rintro (⟨write,value,writing,racing,_⟩ | ⟨write,other,value,otherValue,writing,otherWriting,racing,_⟩)
  · exact (noRaces write).1 racing
  · have same:=accepted_shared_byte_writer_unique profile first second trace complete witness constraints write other byte value otherValue writing otherWriting allocation
    subst other
    obtain ⟨_,conflict,_⟩:=racing
    exact conflict.1 rfl

/-- Every actual post-wait shared byte read is forced to the actual copied
input value by the ORIGINAL source/value/coherence laws in the SAME witness. -/
theorem accepted_shared_load_byte_value (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (read : Nat) (access : MemoryAccess SymbolicByte)
    (actual : (witness.graph (.stream trace memoryPlan)).memory? read=some
      ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some access,none⟩)
    (shared : access.footprint.space=.shared (thread 1).cta) (slot : Fin 2) (byte : Fin 8)
    (observed : SymbolicByte)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read ⟨6,8*slot.val+byte.val⟩ observed) :
    observed=integerBytes 8 (if slot.val=0 then first else second) byte := by
  let physical : PhysicalByte:=⟨6,8*slot.val+byte.val⟩
  let write:=trace.offset 1+(11+2*slot.val)
  have writing:=accepted_shared_tile_write profile first second trace complete witness constraints slot byte
  have cause:=actual_shared_write_read_cause profile trace complete witness constraints write read physical _ observed writing reading rfl
  have untainted:=accepted_shared_load_untainted profile first second trace complete witness constraints read access actual shared physical rfl
  have applicable:=accepted_actual_no_mixed_size_race profile trace complete witness constraints
  have laws:=constraints.enabled_memory_laws applicable
  obtain ⟨source,existsSource,selected,_⟩:=laws.sources read physical ⟨observed,reading⟩ untainted
  cases source with
  | initial=>
    have excluded:=laws.writeBeforeRead write read physical .initial _ writing ⟨observed,reading⟩ cause
      (laws.coherenceStructure.2.2.2 physical write _ writing)
    exact False.elim (excluded selected)
  | event id=>
    have value:=laws.values read physical (.event id) observed reading untainted selected
    obtain ⟨otherSlot,otherByte,_,samePhysical,result⟩:=
      accepted_shared_write_byte_source profile first second trace complete witness constraints id physical observed value rfl
    have offsets:=congrArg PhysicalByte.offset samePhysical
    change 8*slot.val+byte.val=8*otherSlot.val+otherByte.val at offsets
    have leftBound:=byte.isLt
    have rightBound:=otherByte.isLt
    have sameSlot : slot=otherSlot:=Fin.ext (by omega)
    subst otherSlot
    have sameByte : byte=otherByte:=Fin.ext (by omega)
    subst otherByte
    exact result

#print axioms arbitrary_consumer_shared_resolution
#print axioms actual_literal_shared_store_writes
#print axioms accepted_shared_tile_write
#print axioms actual_shared_load_byte_allocation
#print axioms accepted_shared_load_untainted
#print axioms accepted_shared_load_byte_value
end PTX.Model.Tests.TensorMapHistory
