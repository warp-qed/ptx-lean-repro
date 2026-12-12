import Tests.Execution.TensorMapHistory.ConsumerTailAddressSourceProof
import Tests.Execution.TensorMapHistory.ArbitrarySharedRaceRegimeProof
import Common.Proof.Execution.State.ObservedMemorySourceRules
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The real producer's only global read is its complete weak descriptor
read;the fixed host parameter reads use their distinct launch namespace. -/
theorem completed_producer_global_read_source (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (producerKernel profile initial)) (complete : candidate.Complete)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈candidate.events)
    (memoryEvent : event.memory?=some operation) (reading : operation.read=some access)
    (globalAccess : access.footprint.space=.global 0) :
    ∃ old,event=⟨.program ⟨thread 0,3,0,0⟩,.memory ((replacement old).readOperation (thread 0))⟩ ∧
      access=descriptorAccess old := by
  obtain ⟨old,_,_,events⟩:=completed_producer_candidate_source profile initial candidate complete
  rw [events,producer_unknown_candidate_events] at member
  simp [producerReleased,producerUpdated,producerParameters,producerFirst,producerStart,
    parameterResult,MachineState.initial,MachineState.advance,MachineState.write,MachineState.emitMemory,
    TensorMapReplaceData.events] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Event.memory?,TensorMapReplaceData.readOperation,TensorMapReplaceData.writeOperation] at memoryEvent
  · cases memoryEvent
    cases reading
    cases globalAccess
  · cases memoryEvent
    cases reading
    cases globalAccess
  · cases memoryEvent
    exact ⟨old,rfl,(Option.some.inj reading).symm⟩
  · cases memoryEvent
    cases reading

/-- Consumer global reads are exactly its complete descriptor or the data
builder's actual async effects. Both post-wait load addresses are retained
from successful source evaluation and cannot be misclassified as global. -/
theorem completed_consumer_global_read_source (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (consumerKernel profile initial)) (complete : candidate.Complete)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈candidate.events)
    (memoryEvent : event.memory?=some operation) (reading : operation.read=some access)
    (globalAccess : access.footprint.space=.global 0) :
    (∃ map,event=consumerDescriptorEvent map ∧ access=descriptorAccess map) ∨
      (event.origin.asyncIdentity?=some ⟨thread 1,6,0⟩ ∧ operation.attributes.proxy=.async) := by
  obtain ⟨map,effects,query,rounds,access0,access1,_,_,data,_,_,_,events,_,shared0,shared1⟩:=
    completed_consumer_candidate_source_shared_tail profile initial candidate complete
  rw [events] at member
  simp only [consumerSourceEvents,List.mem_append] at member
  rcases member with ((beforeData | issued) | polling) | tail
  · simp [consumerArrived,consumerAsyncFence,consumerInitialized,consumerAcquired,
      consumerParameter,consumerStart,parameterResult,MachineState.advance,
      MachineState.write,MachineState.emitMemory,MachineState.initial] at beforeData
    rcases beforeData with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Event.memory?,controlEvent] at memoryEvent
    cases memoryEvent
    cases reading
    cases globalAccess
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at issued
    rcases issued with ((rfl | rfl | rfl) | effect) | rfl
    · cases memoryEvent
    · cases memoryEvent
    · cases memoryEvent
      exact Or.inl ⟨map,rfl,(Option.some.inj reading).symm⟩
    · right
      have identity:=tma2DElements_async_identity consumerArrived (geometry 1) (coord 1) (memory 1)
        (candidate.oracle (coord 1)) tmaSpec map 0 0 0 query effects data event effect
      refine ⟨identity,?_⟩
      obtain ⟨_,_,_,_,form⟩:=tma2DElements_memory_form consumerArrived (geometry 1) (coord 1) (memory 1)
        (candidate.oracle (coord 1)) tmaSpec map 0 0 0 query effects event operation data effect memoryEvent
      rcases form with ⟨_,_,_,rfl⟩ | ⟨_,_,rfl⟩ <;> rfl
    · cases memoryEvent
  · obtain ⟨n,_,rfl⟩:=List.mem_map.mp polling
    cases memoryEvent
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl
    · cases memoryEvent
    · cases memoryEvent
      cases reading
      rw [shared0] at globalAccess
      cases globalAccess
    · cases memoryEvent
      cases reading
      rw [shared1] at globalAccess
      cases globalAccess
    · cases memoryEvent
    · cases memoryEvent

/-- A source classifier,not a new acceptance condition or memory model. -/
def ActualGlobalReadSource (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte) : Prop :=
  (∃ old,event=⟨.program ⟨thread 0,3,0,0⟩,.memory ((replacement old).readOperation (thread 0))⟩ ∧ access=descriptorAccess old) ∨
  (∃ map,event=consumerDescriptorEvent map ∧ access=descriptorAccess map) ∨
  (event.origin.asyncIdentity?=some ⟨thread 1,6,0⟩ ∧ operation.attributes.proxy=.async) ∨
  (∃ grid : Fin 2,∃ site value,event=observerEvent (geometry grid.val).launch site value)

/-- Complete global-read inventory of BOTH actual snapshots and full actual
Observer domains,with arbitrary Oracle/fuel/map/polling/output. -/
theorem complete_trace_global_read_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈trace.events) (memoryEvent : event.memory?=some operation)
    (reading : operation.read=some access) (globalAccess : access.footprint.space=.global 0) :
    ActualGlobalReadSource event operation access := by
  cases trace with
  | cons producer tail=>
    rw [SequentialTrace.events_cons] at member
    rcases List.mem_append.mp member with fromProducer | later
    · rcases producer.memory_event_source event operation fromProducer memoryEvent with actual | ⟨site,_,equal⟩
      · exact Or.inl (completed_producer_global_read_source profile _ producer.execution complete.1 event operation access actual memoryEvent reading globalAccess)
      · exact Or.inr (Or.inr (Or.inr ⟨⟨0,by decide⟩,site,_,equal⟩))
    · cases tail with
      | cons consumer remaining=>
        cases remaining
        rw [SequentialTrace.events_cons,SequentialTrace.events_nil,List.append_nil] at later
        rcases consumer.memory_event_source event operation later memoryEvent with actual | ⟨site,_,equal⟩
        · rcases completed_consumer_global_read_source profile _ consumer.execution complete.2.1 event operation access actual memoryEvent reading globalAccess with descriptor | data
          · exact Or.inr (Or.inl descriptor)
          · exact Or.inr (Or.inr (Or.inl data))
        · exact Or.inr (Or.inr (Or.inr ⟨⟨1,by decide⟩,site,_,equal⟩))

#print axioms completed_producer_global_read_source
#print axioms completed_consumer_global_read_source
#print axioms complete_trace_global_read_source
end PTX.Model.Tests.TensorMapHistory
