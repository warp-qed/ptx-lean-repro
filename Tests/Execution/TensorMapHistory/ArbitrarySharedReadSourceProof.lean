import Tests.Execution.TensorMapHistory.ArbitrarySharedWriteAcquireProof
import Common.Proof.Execution.State.ObservedReadSourceRules
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem consumer_data_read_global (oracle : Oracle) (map : TensorMap2D)
    (query : Nat) (effects : List (Event SymbolicByte))
    (success : consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1)
      oracle tmaSpec map 0 0 0 1=.ok (query,effects))
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈effects)
    (memoryEvent : event.memory?=some operation) (reading : operation.read=some access) :
    access.footprint.space=.global 0 := by
  obtain ⟨_,payload,_,_,form⟩:=tma2DElements_memory_form
    consumerArrived (geometry 1) (coord 1) (memory 1) oracle tmaSpec map 0 0 0
    query effects event operation success member memoryEvent
  rcases form with ⟨raw,read,made,rfl⟩ | ⟨write,made,rfl⟩
  · cases reading
    obtain ⟨address,resolved,space,_⟩:=makeMemoryAccess_sound (memory 1) (thread 1) .global raw payload payload.size access made
    have actual : address.space=.global 0 := by
      simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,
        AddressModel.truncate64_eq] at resolved
      cases resolved
      rfl
    exact space.trans actual
  · cases reading

/-- The literal consumer's only shared reads are its two real post-wait
loads. Descriptor/data reads remain global,independently of their values. -/
theorem consumer_source_shared_read_is_tail (oracle : Oracle) (map : TensorMap2D)
    (query : Nat) (effects : List (Event SymbolicByte))
    (success : consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1)
      oracle tmaSpec map 0 0 0 1=.ok (query,effects))
    (rounds : Nat) (access0 access1 : MemoryAccess SymbolicByte)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte)
    (member : event∈consumerSourceEvents map effects rounds access0 access1)
    (memoryEvent : event.memory?=some operation) (reading : operation.read=some access)
    (shared : access.footprint.space=.shared (thread 1).cta) :
    event=consumerSourceReadEvent (9+2*rounds) access0 ∨
      event=consumerSourceReadEvent (10+2*rounds) access1 := by
  simp only [consumerSourceEvents,List.mem_append] at member
  rcases member with ((beforeData | issued) | polling) | tail
  · simp [consumerArrived,consumerAsyncFence,consumerInitialized,consumerAcquired,
      consumerParameter,consumerStart,parameterResult,MachineState.advance,
      MachineState.write,MachineState.emitMemory,MachineState.initial] at beforeData
    rcases beforeData with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Event.memory?,controlEvent] at memoryEvent
    cases memoryEvent
    cases reading
    cases shared
  · simp only [tma2DEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at issued
    rcases issued with ((rfl | rfl | rfl) | effect) | rfl
    · cases memoryEvent
    · cases memoryEvent
    · cases memoryEvent
      cases reading
      cases shared
    · have global:=consumer_data_read_global oracle map query effects success event operation access effect memoryEvent reading
      rw [global] at shared
      cases shared
    · cases memoryEvent
  · obtain ⟨n,_,rfl⟩:=List.mem_map.mp polling
    cases memoryEvent
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl | rfl | rfl | rfl | rfl
    · cases memoryEvent
    · exact Or.inl rfl
    · exact Or.inr rfl
    · cases memoryEvent
    · cases memoryEvent

/-- Producer parameters and its two descriptor facets never read shared. -/
theorem completed_producer_no_shared_read (profile : MachineProfile) (initial : InitialMemory)
    (candidate : ExecutionCandidate (producerKernel profile initial)) (complete : candidate.Complete)
    (event : Event SymbolicByte) (operation : MemoryOperation SymbolicByte)
    (access : MemoryAccess SymbolicByte) (member : event∈candidate.events)
    (memoryEvent : event.memory?=some operation) (reading : operation.read=some access)
    (shared : access.footprint.space=.shared (thread 1).cta) : False := by
  obtain ⟨old,_,_,events⟩:=completed_producer_candidate_source profile initial candidate complete
  rw [events,producer_unknown_candidate_events] at member
  simp [producerReleased,producerUpdated,producerParameters,producerFirst,producerStart,
    parameterResult,MachineState.initial,MachineState.advance,MachineState.write,MachineState.emitMemory,
    TensorMapReplaceData.events] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Event.memory?,TensorMapReplaceData.readOperation,TensorMapReplaceData.writeOperation] at memoryEvent
  all_goals cases memoryEvent
  all_goals cases reading
  all_goals cases shared

/-- Actual shared-read source carries its own successful wait from the same
interpreter run,without fixing any number of failed polls. -/
theorem complete_trace_shared_read_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (event : Event SymbolicByte)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (member : event∈trace.events) (memoryEvent : event.memory?=some operation)
    (reading : operation.read=some access)
    (shared : access.footprint.space=.shared (thread 1).cta) :
    ∃ rounds,∃ slot : Fin 2,∃ actualAccess,
      event=consumerSourceReadEvent (9+2*rounds+slot.val) actualAccess ∧
      controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩)∈trace.events := by
  have nonGlobal : ∀ device,access.footprint.space≠.global device := by
    intro device same
    rw [shared] at same
    cases same
  cases trace with
  | cons producer tail=>
    rw [SequentialTrace.events_cons] at member
    rcases List.mem_append.mp member with fromProducer | later
    · have actual:=producer.non_global_read_event_in_execution event operation access fromProducer memoryEvent reading nonGlobal
      exact False.elim (completed_producer_no_shared_read profile _ producer.execution complete.1 event operation access actual memoryEvent reading shared)
    · cases tail with
      | cons consumer remaining=>
        cases remaining
        rw [SequentialTrace.events_cons,SequentialTrace.events_nil,List.append_nil] at later
        have actual:=consumer.non_global_read_event_in_execution event operation access later memoryEvent reading nonGlobal
        obtain ⟨map,effects,query,rounds,access0,access1,_,_,data,_,_,_,events,_⟩:=
          completed_consumer_candidate_source profile _ consumer.execution complete.2.1
        have sourceMember : event∈consumerSourceEvents map effects rounds access0 access1 :=
          Eq.mp (congrArg (fun es=>event∈es) events) actual
        have tail:=consumer_source_shared_read_is_tail (consumer.execution.oracle (coord 1)) map query effects data
          rounds access0 access1 event operation access sourceMember memoryEvent reading shared
        have waitHere : controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩)∈consumer.execution.events := by
          refine Eq.mpr (congrArg (fun es=>controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩)∈es) events) ?_
          simp [consumerSourceEvents]
        have inTrace : controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩)∈
            (SequentialTrace.cons producer (SequentialTrace.cons consumer (SequentialTrace.nil final))).events := by
          simp only [SequentialTrace.events_cons,SequentialTrace.events_nil,List.append_nil,List.mem_append,
            ObservedExecution.events,List.mem_singleton]
          exact Or.inr (Or.inl (Or.inl (Or.inr waitHere)))
        rcases tail with left | right
        · exact ⟨rounds,⟨0,by decide⟩,access0,by simpa using left,inTrace⟩
        · refine ⟨rounds,⟨1,by decide⟩,access1,?_,inTrace⟩
          change event=consumerSourceReadEvent (9+2*rounds+1) access1
          rw [show 9+2*rounds+1=10+2*rounds by omega]
          exact right

#print axioms consumer_data_read_global
#print axioms consumer_source_shared_read_is_tail
#print axioms completed_producer_no_shared_read
#print axioms complete_trace_shared_read_source
end PTX.Model.Tests.TensorMapHistory
