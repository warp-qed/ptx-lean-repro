import Tests.Execution.TensorMapHistory.ControlInventoryProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem producer_core_ownership (event : Event SymbolicByte) (member : event∈producerCore) :
    event.ownershipOK := by
  simp only [producerCore,producerEvents,producerReleased,MachineState.TensorMapReplaceData.events,MachineState.TensorMapReplaceData.readOperation,MachineState.TensorMapReplaceData.writeOperation,producerUpdated,producerParameters,
    producerFirst,producerStart,parameterResult,MachineState.initial,MachineState.advance,
    MachineState.emitMemory,MachineState.write,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
    or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Event.ownershipOK,Event.memory?,EventOrigin.participant,thread,
      MachineState.TensorMapReplaceData.operation]

theorem consumer_core_ownership (first second : BitVec 64) (event : Event SymbolicByte)
    (member : event∈consumerCore first second) : event.ownershipOK := by
  simp only [consumerCore,consumerEvents,consumerInvalidated,consumerSecond,
    consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,consumerArrived,
    consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,consumerStart,
    MachineState.initial,MachineState.advance,MachineState.emitMemory,MachineState.write,
    parameterResult,controlEvent,tma2DEvents,consumerEffects,descriptorEvent,newMap,oldMap,
    TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,
    List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [Event.ownershipOK,Event.memory?,EventOrigin.participant,thread]

theorem observer_ownership {kernel : KernelLaunch} (e : ObservedExecution kernel)
    (event : Event SymbolicByte) (member : event∈e.observerEvents) : event.ownershipOK := by
  obtain ⟨site,_,rfl⟩:=List.mem_map.mp member
  simp [Event.ownershipOK,Event.memory?,observerEvent,EventOrigin.participant]

theorem actual_event_ownership (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).eventOwnership := by
  intro id event selected
  have member : event∈(w.graph (.stream (history profile first second) memoryPlan)).events :=
    List.mem_iff_getElem?.mpr ⟨id,selected⟩
  rw [actual_history_events] at member
  rcases List.mem_append.mp member with producer | rest
  · exact producer_core_ownership event producer
  · rcases List.mem_append.mp rest with observed | rest
    · exact observer_ownership (producerObserved profile first second) event observed
    · rcases List.mem_append.mp rest with consumer | observed
      · exact consumer_core_ownership first second event consumer
      · exact observer_ownership (consumerObserved profile first second) event observed

#print axioms actual_event_ownership
end PTX.Model.Tests.TensorMapHistory
