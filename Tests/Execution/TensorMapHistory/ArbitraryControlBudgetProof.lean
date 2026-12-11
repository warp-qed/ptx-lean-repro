import Tests.Execution.TensorMapHistory.ArbitraryCompletionOrderProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The ACTUAL initialized object,original matching and successful primary
wait derive a16B completion. Neither update order is assumed,and temporary
negative transaction balances remain in the original count semantics. -/
theorem actual_control_transfer_budget (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds) :
    map.transferBytes=16 := by
  have chain:=anchors.program_index_chain _ _ map rounds constraints.mbarriers
  have zero:=actual_control_initial_index_zero profile trace complete witness constraints map rounds projected anchors
  have initialized:=actual_control_initialized_life profile trace complete witness constraints map rounds projected anchors
  have cBefore:=actual_completion_before_wait profile trace complete witness constraints map rounds projected anchors
  have cPositive:=actual_completion_index_positive profile trace complete witness constraints map rounds projected anchors
  have different:=anchors.completion_arrival_distinct _ _ map rounds
  have aBound:=(List.getElem?_eq_some_iff.mp anchors.arrival.position).1
  have cBound:=(List.getElem?_eq_some_iff.mp anchors.completion.position).1
  have wBound:=(List.getElem?_eq_some_iff.mp anchors.waited.position).1
  by_cases arriveFirst : anchors.arrival.index<anchors.completion.index
  · have firstGap:=actual_control_wait_gap profile trace complete witness constraints map rounds projected anchors
      1 anchors.arrival.index (by omega) (by omega)
      (by intro index lower upper;exact ⟨by omega,by omega,by omega,by omega⟩)
    have initialActive : (witness.mbarriers.state ⟨6,128⟩ anchors.arrival.index).active=some oneArrivalCounts := by
      rw [firstGap,initialized]
    obtain ⟨first,firstUpdate,firstActive⟩:=ActualControlAnchor.update_counts _ _ _ anchors.arrival constraints.mbarriers
      ⟨barrierAddress,.release,.cta,.update (.arrive 1 false 16 false) none⟩ rfl
      (.arrive 1 false 16 false) none rfl oneArrivalCounts initialActive
    have middleGap:=actual_control_wait_gap profile trace complete witness constraints map rounds projected anchors
      (anchors.arrival.index+1) anchors.completion.index (by omega) (by omega)
      (by intro index lower upper;exact ⟨by omega,by omega,by omega,by omega⟩)
    have firstAtCompletion : (witness.mbarriers.state ⟨6,128⟩ anchors.completion.index).active=some first := by
      rw [middleGap];exact firstActive
    obtain ⟨second,secondUpdate,secondActive⟩:=ActualControlAnchor.update_counts _ _ _ anchors.completion constraints.mbarriers
      ⟨barrierAddress,.release,.cluster,.update (.completeTx map.transferBytes) none⟩ rfl
      (.completeTx map.transferBytes) none rfl first firstAtCompletion
    have lastGap:=actual_control_wait_gap profile trace complete witness constraints map rounds projected anchors
      (anchors.completion.index+1) anchors.waited.index (by omega) (by omega)
      (by intro index lower upper;exact ⟨by omega,by omega,by omega,by omega⟩)
    obtain ⟨atWait,waitActive,phase⟩:=anchors.successful_wait_counts _ _ map rounds constraints.mbarriers
    rw [lastGap] at waitActive
    have same:=Option.some.inj (waitActive.symm.trans secondActive)
    subst atWait
    exact (MBarrierCounts.single_transfer_budget oneArrivalCounts first second 16 map.transferBytes
      (by decide) rfl rfl rfl (Or.inl ⟨firstUpdate,secondUpdate⟩) (by omega)).symm
  · have completeFirst : anchors.completion.index<anchors.arrival.index:=by omega
    have firstGap:=actual_control_wait_gap profile trace complete witness constraints map rounds projected anchors
      1 anchors.completion.index (by omega) (by omega)
      (by intro index lower upper;exact ⟨by omega,by omega,by omega,by omega⟩)
    have initialActive : (witness.mbarriers.state ⟨6,128⟩ anchors.completion.index).active=some oneArrivalCounts := by
      rw [firstGap,initialized]
    obtain ⟨first,firstUpdate,firstActive⟩:=ActualControlAnchor.update_counts _ _ _ anchors.completion constraints.mbarriers
      ⟨barrierAddress,.release,.cluster,.update (.completeTx map.transferBytes) none⟩ rfl
      (.completeTx map.transferBytes) none rfl oneArrivalCounts initialActive
    have middleGap:=actual_control_wait_gap profile trace complete witness constraints map rounds projected anchors
      (anchors.completion.index+1) anchors.arrival.index (by omega) (by omega)
      (by intro index lower upper;exact ⟨by omega,by omega,by omega,by omega⟩)
    have firstAtArrival : (witness.mbarriers.state ⟨6,128⟩ anchors.arrival.index).active=some first := by
      rw [middleGap];exact firstActive
    obtain ⟨second,secondUpdate,secondActive⟩:=ActualControlAnchor.update_counts _ _ _ anchors.arrival constraints.mbarriers
      ⟨barrierAddress,.release,.cta,.update (.arrive 1 false 16 false) none⟩ rfl
      (.arrive 1 false 16 false) none rfl first firstAtArrival
    have lastGap:=actual_control_wait_gap profile trace complete witness constraints map rounds projected anchors
      (anchors.arrival.index+1) anchors.waited.index (by omega) (by omega)
      (by intro index lower upper;exact ⟨by omega,by omega,by omega,by omega⟩)
    obtain ⟨atWait,waitActive,phase⟩:=anchors.successful_wait_counts _ _ map rounds constraints.mbarriers
    rw [lastGap] at waitActive
    have same:=Option.some.inj (waitActive.symm.trans secondActive)
    subst atWait
    exact (MBarrierCounts.single_transfer_budget oneArrivalCounts first second 16 map.transferBytes
      (by decide) rfl rfl rfl (Or.inr ⟨firstUpdate,secondUpdate⟩) (by omega)).symm

/-- ONE original Consistent witness derives the real map's budget and
completion-before-wait from its actual source projection and protocol. -/
theorem consistent_actual_transfer_budget (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace memoryPlan)) :
    ∃ witness,CandidateConstraints (.stream trace memoryPlan) witness ∧
      ∃ map rounds,map.valid ∧
        mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds ∧
        ∃ anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds,
          map.transferBytes=16 ∧ anchors.completion.index<anchors.waited.index := by
  obtain ⟨witness,constraints⟩:=consistent.2
  obtain ⟨map,rounds,valid,projected,⟨anchors⟩⟩:=accepted_actual_control_anchors profile trace complete witness constraints
  exact ⟨witness,constraints,map,rounds,valid,projected,anchors,
    actual_control_transfer_budget profile trace complete witness constraints map rounds projected anchors,
    actual_completion_before_wait profile trace complete witness constraints map rounds projected anchors⟩

#print axioms actual_control_transfer_budget
#print axioms consistent_actual_transfer_budget
/-- Every ACTUAL complete-tx control record has the derived budget,not only
an existential map chosen when displaying the source projection. -/
theorem accepted_actual_complete_tx_bytes (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (id : Nat) (record : MBarrierRecord) (bytes : Nat)
    (found : (witness.graph (.stream trace memoryPlan)).mbarrier? id=some record)
    (operation : record.operation=.update (.completeTx bytes) none) : bytes=16 := by
  obtain ⟨map,rounds,_,projected,⟨anchors⟩⟩:=accepted_actual_control_anchors profile trace complete witness constraints
  have budget:=actual_control_transfer_budget profile trace complete witness constraints map rounds projected anchors
  obtain ⟨object,index,_,position⟩:=constraints.mbarriers.covers id record found
  obtain ⟨_,_,_,_,entries⟩:=accepted_control_history_source profile trace complete witness constraints
  have same:=(entries object index id position).1
  subst object
  rcases actual_control_entry_cases profile trace complete witness constraints map rounds projected anchors index id record position found with
    ⟨_,actual⟩ | ⟨_,actual⟩ | ⟨_,actual⟩ | ⟨_,actual⟩ | ⟨wait,actual⟩
  · rw [operation] at actual;cases actual
  · rw [operation] at actual;cases actual
  · have equal:=operation.symm.trans actual
    have count:=MBarrierCountUpdate.completeTx.inj (MBarrierOperation.update.inj equal).1
    exact count.trans budget
  · rw [operation] at actual;cases actual
  · rw [operation] at actual;cases actual

/-- A map in any real interpreter-emitted completion has16 transfer bytes.
It need not have been identified with newMap or assumed fresh. -/
theorem accepted_actual_tma_map_bytes (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (id : Nat) (map : TensorMap2D)
    (actual : (witness.graph (.stream trace memoryPlan)).event? id=some (consumerUnknownCompletion map)) :
    map.transferBytes=16 := by
  apply accepted_actual_complete_tx_bytes profile trace complete witness constraints id
    ⟨barrierAddress,.release,.cluster,.update (.completeTx map.transferBytes) none⟩ map.transferBytes
  · simp only [ExecutionGraph.mbarrier?,actual,consumerUnknownCompletion]
  · rfl

theorem consistent_all_complete_tx_bytes (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace memoryPlan)) :
    ∃ witness,CandidateConstraints (.stream trace memoryPlan) witness ∧
      ∀ id record bytes,(witness.graph (.stream trace memoryPlan)).mbarrier? id=some record →
        record.operation=.update (.completeTx bytes) none → bytes=16 := by
  obtain ⟨witness,constraints⟩:=consistent.2
  exact ⟨witness,constraints,fun id record bytes found operation=>
    accepted_actual_complete_tx_bytes profile trace complete witness constraints id record bytes found operation⟩

#print axioms accepted_actual_complete_tx_bytes
#print axioms accepted_actual_tma_map_bytes
#print axioms consistent_all_complete_tx_bytes
end PTX.Model.Tests.TensorMapHistory
