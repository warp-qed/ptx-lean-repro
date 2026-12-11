import Tests.Execution.TensorMapHistory.OrderInventoryProof
import Tests.Execution.TensorMapHistory.AsyncIdentityProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- Partition of the original common list, including every Observer. -/
theorem actual_event_partition (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (event : Event SymbolicByte)
    (found : (w.graph (.stream (history profile first second) memoryPlan)).event? id=some event) :
    (id<9 ∧ producerCore[id]?=some event) ∨
      (9 ≤ id ∧ id<169 ∧ event∈(producerObserved profile first second).observerEvents) ∨
      (169 ≤ id ∧ id<190 ∧ (consumerCore first second)[id-169]?=some event) ∨
      (190 ≤ id ∧ event∈(consumerObserved profile first second).observerEvents) := by
  change (w.graph (.stream (history profile first second) memoryPlan)).events[id]?=some event at found
  rw [actual_history_events] at found
  simp only [List.getElem?_append,producer_core_length,consumer_core_length,
    producer_observers_length] at found
  split at found
  · exact Or.inl ⟨by assumption,found⟩
  · split at found
    · exact Or.inr (Or.inl ⟨by omega,by omega,List.mem_iff_getElem?.mpr ⟨_,found⟩⟩)
    · change (if id-9-160<21 then (consumerCore first second)[id-9-160]?
          else (consumerObserved profile first second).observerEvents[id-9-160-21]?)=some event at found
      by_cases inside : id-9-160<21
      · rw [ite_eq_left inside] at found
        have index : id-9-160=id-169:=by omega
        rw [index] at found
        exact Or.inr (Or.inr (Or.inl ⟨by omega,by omega,found⟩))
      · rw [ite_eq_right inside] at found
        exact Or.inr (Or.inr (Or.inr ⟨by omega,List.mem_iff_getElem?.mpr ⟨_,found⟩⟩))

/-- Source-derived positions of synchronization endpoints. No new relation
is inferred from these positions; existing relation edges must imply them. -/
def ordinalShape (id : Nat) (event : Event SymbolicByte) : Prop :=
  match event.origin with
  | .observer launch _=>
      (launch=(geometry 0).launch ∧ 9 ≤ id) ∨ (launch=(geometry 1).launch ∧ 190 ≤ id)
  | .asynchronous issuer instruction agent slot=>
      issuer=thread 1 ∧ instruction=6 ∧
        ((agent=1 ∧ slot=0 ∧ id=178) ∨ (agent=0 ∧ 1 ≤ slot ∧ slot ≤ 5 ∧ id=178+slot))
  | .program point=>match event.kind with
      | .threadStart=>(point.thread=thread 0 ∧ id=1) ∨ (point.thread=thread 1 ∧ id=170)
      | .threadExit=>(point.thread=thread 0 ∧ id=7) ∨ (point.thread=thread 1 ∧ id=188)
      | _=>True
  | .boundary launch=>match event.kind with
      | .boundary .kernelStart=>(launch=(geometry 0).launch ∧ id=0) ∨ (launch=(geometry 1).launch ∧ id=169)
      | .boundary .kernelEnd=>(launch=(geometry 0).launch ∧ id=8) ∨ (launch=(geometry 1).launch ∧ id=189)
      | _=>False

theorem producer_core_ordinal (id : Nat) (event : Event SymbolicByte)
    (found : producerCore[id]?=some event) : ordinalShape id event := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (restIndex))))))))) <;> simp_all [producerCore,producerEvents,producerReleased,MachineState.TensorMapReplaceData.events,MachineState.TensorMapReplaceData.readOperation,MachineState.TensorMapReplaceData.writeOperation,producerUpdated,producerParameters,
    producerFirst,producerStart,parameterResult,MachineState.initial,MachineState.advance,
    MachineState.emitMemory,MachineState.write]
  all_goals subst event;simp [ordinalShape,thread]

theorem consumer_core_ordinal (first second : BitVec 64) (id : Nat) (event : Event SymbolicByte)
    (found : (consumerCore first second)[id]?=some event) : ordinalShape (169+id) event := by
  rcases id with  _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | ( _ | (restIndex))))))))))))))))))))) <;> simp_all [consumerCore,consumerEvents,consumerInvalidated,consumerSecond,
    consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,consumerArrived,
    consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,consumerStart,
    MachineState.initial,MachineState.advance,MachineState.emitMemory,MachineState.write,
    parameterResult,controlEvent,tma2DEvents,consumerEffects,descriptorEvent,newMap,oldMap,
    TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes]
  all_goals subst event;simp [ordinalShape,thread]

theorem actual_event_ordinals (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (event : Event SymbolicByte)
    (found : (w.graph (.stream (history profile first second) memoryPlan)).event? id=some event) :
    ordinalShape id event := by
  rcases actual_event_partition w profile first second id event found with
    ⟨_,core⟩ | ⟨lower,_,observed⟩ | ⟨lower,_,core⟩ | ⟨lower,observed⟩
  · exact producer_core_ordinal id event core
  · obtain ⟨site,_,rfl⟩:=List.mem_map.mp observed
    exact Or.inl ⟨rfl,lower⟩
  · have actual:=consumer_core_ordinal first second (id-169) event core
    have index : 169+(id-169)=id:=by omega
    rwa [index] at actual
  · obtain ⟨site,_,rfl⟩:=List.mem_map.mp observed
    exact Or.inr ⟨rfl,lower⟩

theorem actual_completion_forward (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (x y : Nat)
    (edge : (w.graph (.stream (history profile first second) memoryPlan)).completionSW x y) : x<y := by
  rcases edge with ⟨a,b,p,launch,hx,hy,ho,hk,hbo,hbk,same⟩ |
    ⟨a,b,launch,address,hx,hy,ho,hk,hbo,_⟩ |
    ⟨a,b,p,launch,hx,hy,ho,hk,hbo,hbk,same⟩ |
    ⟨a,b,issuer,instruction,agent,slot,launch,hx,hy,ho,hbo,hbk,same⟩
  · have hxs:=actual_event_ordinals w profile first second x a hx
    have hys:=actual_event_ordinals w profile first second y b hy
    simp only [ordinalShape,ho,hk] at hxs
    simp only [ordinalShape,hbo,hbk] at hys
    rcases hxs with ⟨ownerX,indexX⟩ | ⟨ownerX,indexX⟩ <;>
      rcases hys with ⟨ownerY,indexY⟩ | ⟨ownerY,indexY⟩ <;>
      simp_all [thread,geometry,coord,LaunchGeometry.threadId,ThreadId.launch] <;> omega
  · have hxs:=actual_event_ordinals w profile first second x a hx
    have hys:=actual_event_ordinals w profile first second y b hy
    simp only [ordinalShape,ho,hk] at hxs
    simp only [ordinalShape,hbo] at hys
    rcases hxs with ⟨ownerX,indexX⟩ | ⟨ownerX,indexX⟩ <;>
      rcases hys with ⟨ownerY,indexY⟩ | ⟨ownerY,indexY⟩ <;>
      simp_all [thread,geometry,coord,LaunchGeometry.threadId,ThreadId.launch] <;> omega
  · have hxs:=actual_event_ordinals w profile first second x a hx
    have hys:=actual_event_ordinals w profile first second y b hy
    simp only [ordinalShape,ho,hk] at hxs
    simp only [ordinalShape,hbo,hbk] at hys
    rcases hxs with ⟨ownerX,indexX⟩ | ⟨ownerX,indexX⟩ <;>
      rcases hys with ⟨ownerY,indexY⟩ | ⟨ownerY,indexY⟩ <;>
      simp_all [thread,geometry,coord,LaunchGeometry.threadId,ThreadId.launch] <;> omega
  · have hxs:=actual_event_ordinals w profile first second x a hx
    have hys:=actual_event_ordinals w profile first second y b hy
    simp only [ordinalShape,ho] at hxs
    simp only [ordinalShape,hbo,hbk] at hys
    obtain ⟨owner,instruction,positions⟩:=hxs
    rcases hys with ⟨ownerY,indexY⟩ | ⟨ownerY,indexY⟩ <;>
      simp_all [thread,geometry,coord,LaunchGeometry.threadId,ThreadId.launch] <;> omega

theorem actual_async_issue_forward (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (x y : Nat)
    (edge : (w.graph (.stream (history profile first second) memoryPlan)).asyncIssueOrder x y) : x<y := by
  obtain ⟨⟨point,record,event,issue,found,identity⟩,_,_⟩:=edge
  have shape:=actual_event_ordinals w profile first second y event found
  rcases actual_issue_inventory w profile first second x point record issue with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    cases origin : event.origin <;>
      simp [origin,EventOrigin.asyncIdentity?,dataIssueRecord,descriptorIssueRecord] at identity
    simp [ordinalShape,origin] at shape
    omega

#print axioms actual_completion_forward
#print axioms actual_async_issue_forward
end PTX.Model.Tests.TensorMapHistory
