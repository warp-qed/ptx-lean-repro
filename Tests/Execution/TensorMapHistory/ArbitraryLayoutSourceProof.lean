import Tests.Execution.TensorMapHistory.ArbitraryWriteSourceProof
import Tests.Execution.TensorMapHistory.ResourceLayoutProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The actual plan cannot identify distinct local allocations,even for an
arbitrary trace/input/output. This is a property of its checked realization. -/
theorem arbitrary_resolution_identity {stages : List SequentialStage}
    {incoming final : InitialMemory} (trace : SequentialTrace stages incoming final)
    (stage : Nat) (localByte physical : PhysicalByte)
    (resolved : memoryPlan.resolve trace stage localByte=some physical) : localByte=physical := by
  obtain ⟨life,binding,_,_,offset,_⟩:=(memoryPlan.resolve_spec trace stage localByte physical).mp resolved
  have allocation:=local_allocation_identity stage localByte.allocation physical.allocation binding
  cases localByte;cases physical;simp_all

theorem arbitrary_persistent_resolution {stages : List SequentialStage}
    {incoming final : InitialMemory} (trace : SequentialTrace stages incoming final)
    (stage : Nat) (byte : PhysicalByte) (persistent : byte.allocation<3) :
    memoryPlan.resolve trace stage byte=some byte := by
  simp [SequentialMemoryPlan.resolve,SequentialMemoryPlan.initialByte?,memoryPlan,
    localAllocation,allocationLifetime,persistent,SequentialAllocationLifetime.activeAt]

theorem arbitrary_persistent_W0 {stages : List SequentialStage}
    {incoming final : InitialMemory} (trace : SequentialTrace stages incoming final)
    (byte : PhysicalByte) (persistent : byte.allocation<3) :
    memoryPlan.initialImage trace byte=incoming byte := by
  simp [SequentialMemoryPlan.initialImage,SequentialMemoryPlan.initialByte?,memoryPlan,
    allocationLifetime,persistent]

/-- Actual event-local mapping,not the first launch's layout substituted for
all historical accesses. Values and witness relations do not enter this fact. -/
theorem arbitrary_graph_address_class (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (id : Nat) (address : ByteAddress) (byte : PhysicalByte)
    (mapped : (witness.graph (.stream trace memoryPlan)).layoutAt id address=some byte) :
    ∃ grid,MappedAddress grid address byte := by
  cases locatedAt : trace.locate id with
  | none=>simp [ConsistencyWitness.graph,ExecutionContext.graph,SequentialMemoryPlan.graph,
      ExecutionGraph.layoutAt,SequentialMemoryPlan.eventContexts,locatedAt] at mapped
  | some located=>
    have eventLayout:=memoryPlan.graph_layoutAt trace witness.rf witness.co witness.sc id located locatedAt
    change (witness.graph (.stream trace memoryPlan)).layoutAt id=_ at eventLayout
    rw [eventLayout] at mapped
    obtain ⟨localByte,original,resolved⟩:=(memoryPlan.layout_spec trace located.stage located.layout address byte).mp mapped
    have same:=arbitrary_resolution_identity trace located.stage localByte byte resolved
    subst localByte
    have snapshot:=(trace.locate_snapshot id located locatedAt)
    obtain ⟨stage,member,_,_,memorySame⟩:=trace.snapshot_stage_data located.snapshot (List.mem_of_getElem? snapshot)
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · refine ⟨0,memory_address_class 0 address byte ?_⟩
      change located.snapshot.kernel.memory.layout address=some byte at original
      rw [memorySame] at original
      exact original
    · refine ⟨1,memory_address_class 1 address byte ?_⟩
      change located.snapshot.kernel.memory.layout address=some byte at original
      rw [memorySame] at original
      exact original

/-- Every write to the physical descriptor allocation is the real event5,
including all actual history layouts. Shared/parameter aliases are excluded
by source layout and allocation realization,not by an assumed write set. -/
theorem accepted_descriptor_writer_is_five (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (writing : (witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value)
    (descriptor : byte.allocation=0) : id=5 := by
  obtain ⟨operation,found,access,facet,address,payload,mapped⟩:=writing
  obtain ⟨grid,classification⟩:=arbitrary_graph_address_class profile trace witness id address byte mapped
  have globalAddress : address.space=.global 0 := by
    rcases classification with ⟨globalAddress,_⟩ | ⟨_,allocation,_⟩ | ⟨_,allocation,_⟩
    · exact globalAddress
    · omega
    · omega
  have inside : access.footprint.contains address := by
    by_contra outside
    simp [MemoryAccess.atAddress,outside] at payload
  exact accepted_stream_global_write_is_five profile trace complete memoryPlan witness constraints
    id operation access found facet 0 (inside.1.symm.trans globalAddress)

#print axioms arbitrary_graph_address_class
#print axioms accepted_descriptor_writer_is_five
#print axioms arbitrary_persistent_W0
end PTX.Model.Tests.TensorMapHistory
