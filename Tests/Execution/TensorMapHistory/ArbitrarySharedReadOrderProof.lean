import Tests.Execution.TensorMapHistory.ArbitrarySharedReadSourceProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The actual source projection contains exactly one successful wait.
Its dynamic clock identifies the polling count used by the same anchors. -/
theorem actual_successful_wait_rounds (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (map : TensorMap2D) (rounds sourceRounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (member : controlEvent (7+2*sourceRounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩)∈trace.events) :
    sourceRounds=rounds := by
  have source : controlEvent (7+2*sourceRounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩)∈consumerControlSourceEvents map rounds := by
    rw [←projected]
    exact (mem_mbarrierEvents _ _).mpr ⟨member,_,rfl⟩
  simp only [consumerControlSourceEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at source
  rcases source with ((init | arrive | completion) | polls) | (waited | invalid)
  · have kind:=congrArg Event.kind init
    cases kind
  · have kind:=congrArg Event.kind arrive
    cases kind
  · have kind:=congrArg Event.kind completion
    cases kind
  · obtain ⟨n,_,equal⟩:=List.mem_map.mp polls
    have kind:=congrArg Event.kind equal
    cases kind
  · have clocks:=congrArg (fun event : Event SymbolicByte=>event.origin.programPoint.map ProgramPoint.instruction) waited
    simp only [controlEvent,EventOrigin.programPoint,Option.map_some] at clocks
    have values:=Option.some.inj clocks
    omega
  · have kind:=congrArg Event.kind invalid
    cases kind

/-- All actual shared reads follow the SAME acquired wait in original po,
including every admitted finite polling delay;their proxy is generic. -/
theorem actual_shared_read_after_wait (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (found : (witness.graph (.stream trace memoryPlan)).memory? id=some operation)
    (reading : operation.read=some access)
    (shared : access.footprint.space=.shared (thread 1).cta) :
    (witness.graph (.stream trace memoryPlan)).po anchors.waited.id id ∧
      (witness.graph (.stream trace memoryPlan)).memoryProxy id .generic := by
  have lookupData : ∃ event,(witness.graph (.stream trace memoryPlan)).event? id=some event ∧ event.memory?=some operation :=
    Option.bind_eq_some_iff.mp found
  obtain ⟨event,lookup,kind⟩:=lookupData
  obtain ⟨sourceRounds,slot,actualAccess,source,waitMember⟩:=complete_trace_shared_read_source profile trace complete
    event operation access (List.mem_of_getElem? lookup) kind reading shared
  have same:=actual_successful_wait_rounds profile trace witness map rounds sourceRounds projected waitMember
  subst sourceRounds
  have atRead : (witness.graph (.stream trace memoryPlan)).event? id=
      some (consumerSourceReadEvent (9+2*rounds+slot.val) actualAccess):=lookup.trans (congrArg some source)
  have memory : operation=⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some actualAccess,none⟩ := by
    subst event
    exact (Option.some.inj kind).symm
  refine ⟨?_,⟨operation,found,by rw [memory]⟩⟩
  refine ⟨⟨thread 1,7+2*rounds,0,0⟩,⟨thread 1,9+2*rounds+slot.val,0,0⟩,?_,?_,⟨rfl,Or.inl (by change 7+2*rounds<9+2*rounds+slot.val;omega)⟩⟩
  · simp only [ExecutionGraph.programPoint,anchors.waited.lookup,Option.bind_some,Event.programPoint,controlEvent,EventOrigin.programPoint]
  · simp only [ExecutionGraph.programPoint,atRead,Option.bind_some,Event.programPoint,consumerSourceReadEvent,EventOrigin.programPoint]

#print axioms actual_successful_wait_rounds
#print axioms actual_shared_read_after_wait
end PTX.Model.Tests.TensorMapHistory
