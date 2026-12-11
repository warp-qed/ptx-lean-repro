import Tests.Execution.TensorMapHistory.EventProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

def producerCore : List (Event SymbolicByte) :=
  [⟨.boundary (geometry 0).launch,.boundary .kernelStart⟩]++producerEvents++
    [⟨.boundary (geometry 0).launch,.boundary .kernelEnd⟩]
def consumerCore (first second : BitVec 64) : List (Event SymbolicByte) :=
  [⟨.boundary (geometry 1).launch,.boundary .kernelStart⟩]++consumerEvents first second++
    [⟨.boundary (geometry 1).launch,.boundary .kernelEnd⟩]

theorem producer_core_length : producerCore.length=9 := rfl
theorem consumer_core_length (first second : BitVec 64) : (consumerCore first second).length=21 := rfl

theorem actual_history_events (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).events=
      producerCore++((producerObserved profile first second).observerEvents++
        (consumerCore first second++(consumerObserved profile first second).observerEvents)) := by
  change (history profile first second).events=_
  have separated : (history profile first second).events=
      (producerObserved profile first second).events++(consumerObserved profile first second).events := by
    simp only [history,SequentialTrace.events_cons,SequentialTrace.events_nil,List.append_nil]
  rw [separated,producer_observed_events,consumer_observed_events]
  simp only [producerCore,consumerCore,List.append_assoc]

/-- Exact projection of the common mbarrier getter, used only to normalize
the proved event list. This is not a second interpreter or legality rule. -/
def controlOf (event : Event SymbolicByte) : Option MBarrierRecord :=
  match event.kind with | .mbarrier record=>some record | _=>none
def controlAt (events : List (Event SymbolicByte)) (index : Nat) : Option MBarrierRecord :=
  events[index]?.bind controlOf

theorem control_at_append (left right : List (Event SymbolicByte)) (index : Nat) :
    controlAt (left++right) index=
      if index<left.length then controlAt left index else controlAt right (index-left.length) := by
  by_cases before : index<left.length <;>
    simp [controlAt,List.getElem?_append,before]

theorem observer_controls_absent {kernel : KernelLaunch} (e : ObservedExecution kernel) (index : Nat) :
    controlAt e.observerEvents index=none := by
  unfold controlAt ObservedExecution.observerEvents
  rw [List.getElem?_map]
  cases e.domain.sites[index]? <;> rfl

theorem producer_observers_length (profile : MachineProfile) (first second : BitVec 64) :
    (producerObserved profile first second).observerEvents.length=160 := by
  simp only [ObservedExecution.observerEvents,List.length_map]
  change globalSites.length=160
  rfl

theorem consumer_observers_length (profile : MachineProfile) (first second : BitVec 64) :
    (consumerObserved profile first second).observerEvents.length=160 := by
  simp only [ObservedExecution.observerEvents,List.length_map]
  change globalSites.length=160
  rfl


theorem actual_control_lookup (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (index : Nat) :
    (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? index=
      if index<9 then controlAt producerCore index
      else if index-9<160 then none
      else if index-9-160<21 then controlAt (consumerCore first second) (index-9-160)
      else none := by
  have projected : (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? index=
      controlAt (w.graph (.stream (history profile first second) memoryPlan)).events index := by
    unfold ExecutionGraph.mbarrier? ExecutionGraph.event? controlAt
    cases (w.graph (.stream (history profile first second) memoryPlan)).events[index]? with
    | none=>rfl
    | some event=>
      rcases event with ⟨origin,kind⟩
      cases kind <;> rfl
  rw [projected,actual_history_events]
  simp only [control_at_append,producer_core_length,consumer_core_length,
    producer_observers_length,consumer_observers_length,observer_controls_absent]

def initRecord : MBarrierRecord := ⟨barrierAddress,.relaxed,.cta,.initialize .v0 1⟩
def arriveRecord : MBarrierRecord := ⟨barrierAddress,.release,.cta,.update (.arrive 1 false 16 false) none⟩
def completeRecord : MBarrierRecord := ⟨barrierAddress,.release,.cluster,.update (.completeTx 16) none⟩
def waitRecord : MBarrierRecord := ⟨barrierAddress,.acquire,.cta,.wait ⟨.primary,.parity 0,true,none⟩⟩
def invalidRecord : MBarrierRecord := ⟨barrierAddress,.relaxed,.cta,.invalidate⟩

theorem producer_controls_absent (index : Nat) : controlAt producerCore index=none := by
  rcases index with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (restIndex))))))))) <;>
    simp [MachineState.TensorMapReplaceData.events,MachineState.TensorMapReplaceData.readOperation,MachineState.TensorMapReplaceData.writeOperation,controlAt,controlOf,producerCore,producerEvents,producerReleased,producerUpdated,
      producerParameters,producerFirst,producerStart,parameterResult,MachineState.initial,
      MachineState.advance,MachineState.emitMemory,MachineState.write]

theorem consumer_core_controls (first second : BitVec 64) (index : Nat) (record : MBarrierRecord)
    (actual : controlAt (consumerCore first second) index=some record) :
    (index=4 ∧ record=initRecord) ∨ (index=6 ∧ record=arriveRecord) ∨
      (index=14 ∧ record=completeRecord) ∨ (index=15 ∧ record=waitRecord) ∨
      (index=18 ∧ record=invalidRecord) := by
  rcases index with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (restIndex))))))))))))))))))))) <;>
    simp_all [controlAt,controlOf,consumerCore,consumerEvents,consumerInvalidated,consumerSecond,
      consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,consumerArrived,
      consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,consumerStart,
      MachineState.initial,MachineState.advance,MachineState.emitMemory,MachineState.write,
      parameterResult,controlEvent,tma2DEvents,consumerEffects,descriptorEvent,newMap,oldMap,
      TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,
      initRecord,arriveRecord,completeRecord,waitRecord,invalidRecord]

/-- Every mbarrier event of the REAL common graph is accounted for,
including the asynchronous complete-tx and the explicit invalidation. -/
theorem actual_control_inventory (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (index : Nat) (record : MBarrierRecord)
    (actual : (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? index=some record) :
    (index=173 ∧ record=initRecord) ∨ (index=175 ∧ record=arriveRecord) ∨
      (index=183 ∧ record=completeRecord) ∨ (index=184 ∧ record=waitRecord) ∨
      (index=187 ∧ record=invalidRecord) := by
  rw [actual_control_lookup] at actual
  split at actual
  · rw [producer_controls_absent] at actual
    cases actual
  · rename_i afterProducer
    split at actual
    · cases actual
    · rename_i afterObserver
      split at actual
      · rcases consumer_core_controls first second _ record actual with
          ⟨pos,rfl⟩ | ⟨pos,rfl⟩ | ⟨pos,rfl⟩ | ⟨pos,rfl⟩ | ⟨pos,rfl⟩
        · exact Or.inl ⟨by omega,rfl⟩
        · exact Or.inr (Or.inl ⟨by omega,rfl⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨by omega,rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,rfl⟩)))
      · cases actual

#print axioms actual_control_inventory
end PTX.Model.Tests.TensorMapHistory
