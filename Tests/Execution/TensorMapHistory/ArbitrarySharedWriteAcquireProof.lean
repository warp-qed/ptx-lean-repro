import Tests.Execution.TensorMapHistory.ArbitraryControlAcquireProof
import Common.Proof.Execution.Collectives.TmaAsyncIdentityRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Every real shared write is data emitted by this consumer's actual TMA,
including arbitrary map contents,finite polling and Observer outputs. -/
theorem complete_trace_shared_write_identity (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈trace.events) (memoryEvent : event.memory?=some operation)
    (writing : operation.write=some access)
    (shared : access.footprint.space=.shared (thread 1).cta) :
    event.origin.asyncIdentity?=some ⟨thread 1,6,0⟩ ∧ operation.attributes.proxy=.async := by
  cases trace with
  | cons producer tail=>
    rw [SequentialTrace.events_cons] at member
    rcases List.mem_append.mp member with fromProducer | later
    · have actual:=producer.write_event_in_execution event operation access fromProducer memoryEvent writing
      obtain ⟨old,_,_,footprint⟩:=completed_producer_write_source profile _ producer.execution complete.1
        event operation access actual memoryEvent writing
      rw [footprint] at shared
      cases shared
    · cases tail with
      | cons consumer remaining=>
        cases remaining
        rw [SequentialTrace.events_cons,SequentialTrace.events_nil,List.append_nil] at later
        have actual:=consumer.write_event_in_execution event operation access later memoryEvent writing
        obtain ⟨map,effects,query,rounds,access0,access1,_,_,data,_,_,_,events,_⟩:=
          completed_consumer_candidate_source profile _ consumer.execution complete.2.1
        have member : event∈consumerSourceEvents map effects rounds access0 access1 :=
          Eq.mp (congrArg (fun es=>event∈es) events) actual
        have effect:=consumer_source_write_is_effect map effects rounds access0 access1 event operation access member memoryEvent writing
        have identity:=MachineState.tma2DElements_async_identity consumerArrived (geometry 1) (coord 1) (memory 1)
          (consumer.execution.oracle (coord 1)) tmaSpec map 0 0 0 query effects data event effect
        obtain ⟨_,_,_,_,_,equal,_⟩:=consumer_data_write_source (consumer.execution.oracle (coord 1)) map query effects
          data event operation access effect memoryEvent writing
        exact ⟨identity,by rw [equal]⟩

theorem complete_stream_shared_write_identity (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (id : Nat) (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (memoryEvent : (witness.graph (.stream trace memoryPlan)).memory? id=some operation)
    (writing : operation.write=some access)
    (shared : access.footprint.space=.shared (thread 1).cta) :
    ∃ event,(witness.graph (.stream trace memoryPlan)).event? id=some event ∧
      event.origin.asyncIdentity?=some ⟨thread 1,6,0⟩ ∧ operation.attributes.proxy=.async := by
  change (trace.events[id]?).bind Event.memory?=some operation at memoryEvent
  obtain ⟨event,lookup,kind⟩:=Option.bind_eq_some_iff.mp memoryEvent
  have facts:=complete_trace_shared_write_identity profile trace complete event operation access
    (List.mem_of_getElem? lookup) kind writing shared
  exact ⟨event,lookup,facts⟩

/-- ONE original matching witness acquires ALL actual consumer shared writes.
No freshness,noMixed,expected Oracle or desired output is a premise. -/
theorem accepted_actual_shared_writes_acquired (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    ∃ map rounds,∃ anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds,
      ∀ id operation access,(witness.graph (.stream trace memoryPlan)).memory? id=some operation →
        operation.write=some access → access.footprint.space=.shared (thread 1).cta →
        (witness.graph (.stream trace memoryPlan)).bulkAcquiringCompletion witness.mbarriers id anchors.waited.id ∧
          (witness.graph (.stream trace memoryPlan)).memoryProxy id .async := by
  obtain ⟨map,rounds,_,_,anchors,issue,_,linked,_,_,acquired⟩:=
    accepted_actual_acquiring_completion profile trace complete witness constraints
  refine ⟨map,rounds,anchors,?_⟩
  intro id operation access found writing shared
  obtain ⟨event,lookup,identity,proxy⟩:=complete_stream_shared_write_identity profile trace complete witness id operation access found writing shared
  have effect:=actual_completion_data_effect profile trace witness map rounds anchors issue linked id event lookup identity
  exact ⟨acquired id effect (by rw [found];rfl),⟨operation,found,proxy⟩⟩

#print axioms complete_trace_shared_write_identity
#print axioms complete_stream_shared_write_identity
#print axioms accepted_actual_shared_writes_acquired
end PTX.Model.Tests.TensorMapHistory
