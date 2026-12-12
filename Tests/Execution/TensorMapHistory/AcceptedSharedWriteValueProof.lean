import Tests.Execution.TensorMapHistory.AcceptedConsumerDataValueProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Every actual shared writer is one of the TWO real data stores,using
original async-origin uniqueness and the complete actual source inventory. -/
theorem accepted_shared_write_index (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value)
    (shared : byte.allocation=6) : id=trace.offset 1+11 ∨ id=trace.offset 1+13 := by
  obtain ⟨oracle,rounds,access0,access1,_,_,_,_,_,_,_,_,embedded,inventory⟩:=
    accepted_consumer_data_values profile first second trace complete witness constraints
  have firstStore:=embedded 10
    ⟨.asynchronous (thread 1) 6 0 2,.memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess ⟨0,by decide⟩ first)⟩⟩ rfl
  have secondStore:=embedded 12
    ⟨.asynchronous (thread 1) 6 0 4,.memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess ⟨1,by decide⟩ second)⟩⟩ rfl
  obtain ⟨operation,found,access,facet,address,payload,mapped⟩:=writing
  have inside : access.footprint.contains address := by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at payload
  have classified:=arbitrary_consumer_shared_address profile trace witness id address byte mapped shared
  have eventData : ∃ event,(witness.graph (.stream trace memoryPlan)).event? id=some event ∧ event.memory?=some operation:=
    Option.bind_eq_some_iff.mp found
  obtain ⟨event,lookup,kind⟩:=eventData
  have source:=inventory event operation access (List.mem_of_getElem? lookup) kind facet (inside.1.symm.trans classified.1)
  simp only [consumerEffects,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with rfl | rfl | rfl | rfl
  · cases kind
    cases facet
  · exact Or.inl (constraints.asyncSlots id (trace.offset 1+11) _ _ (thread 1) 6 0 2 lookup firstStore.1 rfl rfl)
  · cases kind
    cases facet
  · exact Or.inr (constraints.asyncSlots id (trace.offset 1+13) _ _ (thread 1) 6 0 4 lookup secondStore.1 rfl rfl)

/-- Invert one actual shared store,including its event-local physical
mapping and exact byte index. The allocation realization preserves identity. -/
theorem actual_literal_shared_store_byte (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (id : Nat) (slot : Fin 2) (word : BitVec 64)
    (actual : (witness.graph (.stream trace memoryPlan)).event? id=some
      ⟨.asynchronous (thread 1) 6 0 (2*slot.val+2),.memory
        ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess slot word)⟩⟩)
    (layout : (witness.graph (.stream trace memoryPlan)).layoutAt id=memoryPlan.layout trace 1 (memory 1).layout)
    (byte : PhysicalByte) (value : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value) :
    ∃ index : Fin 8,byte=⟨6,8*slot.val+index.val⟩ ∧ value=integerBytes 8 word index := by
  obtain ⟨operation,found,access,facet,physical⟩:=writing
  have known : (witness.graph (.stream trace memoryPlan)).memory? id=some
      ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess slot word)⟩ := by
    simp only [ExecutionGraph.memory?,actual,Option.bind_some,Event.memory?]
  have same:=Option.some.inj (found.symm.trans known)
  subst operation
  have accessSame : access=sharedAccess slot word:=(Option.some.inj facet).symm
  subst access
  obtain ⟨index,mapped,payload⟩:=(MemoryAccess.atPhysical_iff_index _ _ byte value).mp physical
  change Fin 8 at index
  have localMap : (memory 1).layout ((sharedAccess slot word).footprint.byteAt index)=some ⟨6,8*slot.val+index.val⟩:=by
    fin_cases slot <;> fin_cases index <;> rfl
  change (witness.graph (.stream trace memoryPlan)).layoutAt id ((sharedAccess slot word).footprint.byteAt index)=some byte at mapped
  rw [layout] at mapped
  unfold SequentialMemoryPlan.layout at mapped
  rw [localMap] at mapped
  have samePhysical:=arbitrary_resolution_identity trace 1 ⟨6,8*slot.val+index.val⟩ byte mapped
  exact ⟨index,samePhysical.symm,payload.symm⟩

/-- Exhaustive actual byte-write source for the shared tile. -/
theorem accepted_shared_write_byte_source (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value)
    (shared : byte.allocation=6) :
    ∃ slot : Fin 2,∃ index : Fin 8,id=trace.offset 1+(11+2*slot.val) ∧
      byte=⟨6,8*slot.val+index.val⟩ ∧ value=integerBytes 8 (if slot.val=0 then first else second) index := by
  obtain ⟨oracle,rounds,access0,access1,_,_,_,_,_,_,_,_,embedded,_⟩:=
    accepted_consumer_data_values profile first second trace complete witness constraints
  rcases accepted_shared_write_index profile first second trace complete witness constraints id byte value writing shared with firstId | secondId
  · subst id
    have source:=embedded 10
      ⟨.asynchronous (thread 1) 6 0 2,.memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess ⟨0,by decide⟩ first)⟩⟩ rfl
    obtain ⟨index,physical,payload⟩:=actual_literal_shared_store_byte profile trace witness _ ⟨0,by decide⟩ first source.1 source.2 byte value writing
    exact ⟨⟨0,by decide⟩,index,rfl,physical,payload⟩
  · subst id
    have source:=embedded 12
      ⟨.asynchronous (thread 1) 6 0 4,.memory ⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some (sharedAccess ⟨1,by decide⟩ second)⟩⟩ rfl
    obtain ⟨index,physical,payload⟩:=actual_literal_shared_store_byte profile trace witness _ ⟨1,by decide⟩ second source.1 source.2 byte value writing
    exact ⟨⟨1,by decide⟩,index,rfl,physical,payload⟩

/-- One physical shared byte has exactly one possible actual writer id,
including arbitrary finite polling and full actual Observer histories. -/
theorem accepted_shared_byte_writer_unique (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (left right : Nat) (byte : PhysicalByte) (leftValue rightValue : SymbolicByte)
    (leftWrite : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes left byte leftValue)
    (rightWrite : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes right byte rightValue)
    (shared : byte.allocation=6) : left=right := by
  obtain ⟨leftSlot,leftIndex,leftId,leftByte,_⟩:=accepted_shared_write_byte_source profile first second trace complete witness constraints left byte leftValue leftWrite shared
  obtain ⟨rightSlot,rightIndex,rightId,rightByte,_⟩:=accepted_shared_write_byte_source profile first second trace complete witness constraints right byte rightValue rightWrite shared
  have offsets:=congrArg PhysicalByte.offset (leftByte.symm.trans rightByte)
  change 8*leftSlot.val+leftIndex.val=8*rightSlot.val+rightIndex.val at offsets
  have leftBound:=leftIndex.isLt
  have rightBound:=rightIndex.isLt
  have sameSlot : leftSlot.val=rightSlot.val:=by omega
  rw [leftId,rightId,sameSlot]

#print axioms accepted_shared_write_index
#print axioms actual_literal_shared_store_byte
#print axioms accepted_shared_write_byte_source
#print axioms accepted_shared_byte_writer_unique
end PTX.Model.Tests.TensorMapHistory
