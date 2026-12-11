import Tests.Execution.TensorMapHistory.ArbitraryControlIdentityProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- A successful event-local mapping of the actual barrier is the consumer's
physical shared object6:128,never persistent data or another launch's private bytes. -/
theorem arbitrary_barrier_object (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (id : Nat) (object : PhysicalByte)
    (mapped : (witness.graph (.stream trace memoryPlan)).layoutAt id barrierAddress=some object) :
    object=⟨6,128⟩ := by
  obtain ⟨grid,classification⟩:=arbitrary_graph_address_class profile trace witness id barrierAddress object mapped
  rcases classification with ⟨space,_⟩ | ⟨space,_,_⟩ | ⟨space,allocation,offset,_⟩
  · simp [barrierAddress] at space
  · simp [barrierAddress] at space
  · change MemorySpace.shared (thread 1).cta=MemorySpace.shared (thread grid).cta at space
    have owner:=MemorySpace.shared.inj space
    have equal:=congrArg (fun owner : CTAId=>owner.cluster.grid) owner
    change 1=grid at equal
    subst grid
    change object.offset=128 at offset
    cases object
    simp_all

theorem consumer_control_source_address (map : TensorMap2D) (rounds : Nat)
    (event : Event SymbolicByte) (record : MBarrierRecord)
    (member : event∈consumerControlSourceEvents map rounds) (kind : event.kind=.mbarrier record) :
    record.address=barrierAddress := by
  simp only [consumerControlSourceEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with (core | polls) | tail
  · rcases core with rfl | rfl | rfl <;> cases kind <;> rfl
  · obtain ⟨n,_,rfl⟩:=List.mem_map.mp polls
    cases kind
    rfl
  · rcases tail with rfl | rfl <;> cases kind <;> rfl

#print axioms arbitrary_barrier_object
#print axioms consumer_control_source_address
end PTX.Model.Tests.TensorMapHistory
