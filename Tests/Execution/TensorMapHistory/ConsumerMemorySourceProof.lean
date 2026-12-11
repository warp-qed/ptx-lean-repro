import Tests.Execution.TensorMapHistory.ConsumerCandidateSourceProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- A source-list write cannot come from parameters,descriptor reads,polling,
barrier control or the read-only tail. This holds for arbitrary map and delay. -/
theorem consumer_source_write_is_effect (map : TensorMap2D)
    (effects : List (Event SymbolicByte)) (rounds : Nat)
    (access0 access1 : MemoryAccess SymbolicByte) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈consumerSourceEvents map effects rounds access0 access1)
    (memoryEvent : event.memory?=some operation) (writing : operation.write=some access) :
    event∈effects := by
  simp only [consumerSourceEvents,List.mem_append] at member
  rcases member with ((beforeData | issued) | polling) | tail
  · simp [consumerArrived,consumerAsyncFence,consumerInitialized,consumerAcquired,
      consumerParameter,consumerStart,parameterResult,MachineState.advance,
      MachineState.write,MachineState.emitMemory,MachineState.initial] at beforeData
    rcases beforeData with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Event.memory?,controlEvent] at memoryEvent
    cases memoryEvent
    cases writing
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at issued
    rcases issued with ((rfl | rfl | rfl) | effect) | rfl
    · cases memoryEvent
    · cases memoryEvent
    · cases memoryEvent
      cases writing
    · exact effect
    · cases memoryEvent
  · obtain ⟨n,_,rfl⟩:=List.mem_map.mp polling
    cases memoryEvent
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl
    · cases memoryEvent
    · cases memoryEvent
      cases writing
    · cases memoryEvent
      cases writing
    · cases memoryEvent
    · cases memoryEvent

/-- Every data write of the actual consumer is a successful shared::cta
constructor call. Its descriptor,element count and payload remain arbitrary. -/
theorem consumer_data_write_source (oracle : Oracle) (map : TensorMap2D)
    (query : Nat) (effects : List (Event SymbolicByte))
    (success : consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1)
      oracle tmaSpec map 0 0 0 1=.ok (query,effects))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈effects)
    (memoryEvent : event.memory?=some operation) (writing : operation.write=some access) :
    ∃ element payload,element<map.elements ∧ payload.size=map.element.bytes ∧
      makeMemoryAccess (memory 1) (thread 1) .sharedCTA (map.sharedByte 0 element)
        payload payload.size=.ok access ∧
      operation=⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some access⟩ ∧
      access.footprint.space=.shared (thread 1).cta ∧
      access.footprint.size=map.element.bytes ∧
      access.footprint.base.toNat % map.element.bytes=0 := by
  obtain ⟨element,payload,bound,width,form⟩:=tma2DElements_memory_form
    consumerArrived (geometry 1) (coord 1) (memory 1) oracle tmaSpec map 0 0 0
    query effects event operation success member memoryEvent
  rcases form with ⟨raw,read,made,rfl⟩ | ⟨write,made,equal⟩
  · cases writing
  · have same : write=access := by
      have selected:=writing
      rw [equal] at selected
      exact Option.some.inj selected
    subst write
    have shape:=tma2DElements_access_shape consumerArrived (geometry 1) (coord 1)
      (memory 1) oracle tmaSpec map 0 0 0 query effects event operation access
      success member memoryEvent (Or.inr writing)
    obtain ⟨address,resolved,space,rest⟩:=makeMemoryAccess_sound (memory 1)
      (thread 1) .sharedCTA (map.sharedByte 0 element) payload payload.size access made
    have resolvedSpace : address.space=.shared (thread 1).cta := by
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
        AddressModel.truncate64_eq] at resolved
      cases resolved
      rfl
    exact ⟨element,payload,bound,width,made,equal,space.trans resolvedSpace,shape⟩

/-- ANY complete consumer candidate has only the actual shared TMA writes.
No Consistent,memory applicability,expected map/value or bounded polling is assumed. -/
theorem completed_consumer_write_source (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (consumerKernel profile initial)) (complete : candidate.Complete)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈candidate.events)
    (memoryEvent : event.memory?=some operation) (writing : operation.write=some access) :
    access.footprint.space=.shared (thread 1).cta ∧
      ∃ map element payload,MachineState.readTensorMap2D (candidate.oracle (coord 1)) 0=.ok map ∧
        element<map.elements ∧ payload.size=map.element.bytes ∧
        makeMemoryAccess (memory 1) (thread 1) .sharedCTA (map.sharedByte 0 element)
          payload payload.size=.ok access ∧
        operation=⟨.gpuThread (thread 1),.store,⟨.weak,none,.async⟩,none,some access⟩ ∧
        access.footprint.size=map.element.bytes ∧
        access.footprint.base.toNat % map.element.bytes=0 := by
  obtain ⟨map,effects,query,rounds,access0,access1,chosen,_,data,_,_,_,events,_⟩:=
    completed_consumer_candidate_source profile initial candidate complete
  rw [events] at member
  have effect:=consumer_source_write_is_effect map effects rounds access0 access1
    event operation access member memoryEvent writing
  obtain ⟨element,payload,bound,width,made,equal,space,shape⟩:=
    consumer_data_write_source (candidate.oracle (coord 1)) map query effects data
      event operation access effect memoryEvent writing
  exact ⟨space,map,element,payload,chosen,bound,width,made,equal,shape⟩

#print axioms consumer_source_write_is_effect
#print axioms consumer_data_write_source
#print axioms completed_consumer_write_source
end PTX.Model.Tests.TensorMapHistory
