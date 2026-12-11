import Tests.Execution.TensorMapHistory.ArbitraryControlBudgetProof
import Common.Proof.Execution.Collectives.MBarrierLifeFrameRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual count transitions fix the completed primary phase;the selected
wait phase is derived,not an extra property of the Oracle or witness. -/
theorem actual_control_completed_phase (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds) :
    ∃ state,(witness.mbarriers.state ⟨6,128⟩ anchors.completion.index).active=some state ∧
      state.primary=0 ∧ witness.mbarriers.selectedPhase anchors.waited.id=0 := by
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
    have firstPrimary:=MBarrierCounts.arrive_positive_primary_frame oneArrivalCounts first 16 rfl (by decide) firstUpdate
    change first.primary=0 at firstPrimary
    have selected : witness.mbarriers.selectedPhase anchors.waited.id=0 := by
      rcases MBarrierCounts.update_primary_cases first second _ secondUpdate with same | increased
      · omega
      · omega
    exact ⟨first,firstAtCompletion,firstPrimary,selected⟩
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
    have budget:=actual_control_transfer_budget profile trace complete witness constraints map rounds projected anchors
    rw [budget] at firstUpdate
    have computed : oneArrivalCounts.update (.completeTx 16)=.ok ⟨.v0,0,0,1,1,-16,false,0⟩:=rfl
    have firstEq:=Except.ok.inj (firstUpdate.symm.trans computed)
    have firstPrimary : first.primary=0 := by rw [firstEq]
    have selected : witness.mbarriers.selectedPhase anchors.waited.id=0 := by
      rcases MBarrierCounts.update_primary_cases first second _ secondUpdate with same | increased
      · omega
      · omega
    exact ⟨oneArrivalCounts,initialActive,rfl,selected⟩

/-- Every real matching state up to the successful wait retains epoch0.
The actual invalidation is strictly later by original programOrder. -/
theorem actual_control_epoch_prefix (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds)
    (index : Nat) (beforeWait : index ≤ anchors.waited.index) :
    (witness.mbarriers.state ⟨6,128⟩ index).epoch=0 := by
  have chain:=anchors.program_index_chain _ _ map rounds constraints.mbarriers
  have waitBound:=(List.getElem?_eq_some_iff.mp anchors.waited.position).1
  induction index with
  | zero=>rw [constraints.mbarriers.initial];rfl
  | succ index ih=>
    have earlier:=ih (by omega)
    have inside : index<(witness.mbarriers.history ⟨6,128⟩).length:=by omega
    let id:=(witness.mbarriers.history ⟨6,128⟩)[index]'inside
    have position : ExecutionGraph.mbarrierPosition witness.mbarriers ⟨6,128⟩ index id:=
      List.getElem?_eq_getElem inside
    obtain ⟨record,found,_,_⟩:=constraints.mbarriers.entries ⟨6,128⟩ index id position
    have notInvalid : record.operation≠.invalidate := by
      rcases actual_control_entry_cases profile trace complete witness constraints map rounds projected anchors index id record position found with
        ⟨_,operation⟩ | ⟨_,operation⟩ | ⟨_,operation⟩ | ⟨same,_⟩ | ⟨wait,operation⟩
      · simp [operation]
      · simp [operation]
      · simp [operation]
      · omega
      · simp [operation]
    have step:=constraints.mbarriers.transition ⟨6,128⟩ index id record position found
    exact (MBarrierLife.apply_epoch_of_no_invalidation _ _ _ _ notInvalid step).trans earlier

/-- The original observation predicate follows from the actual history and
its own complete-tx link. No phase/lifetime/16B premise is supplied. -/
theorem actual_control_observes_bulk (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds)
    (issue : Nat)
    (linked : (witness.graph (.stream trace memoryPlan)).bulkCompleteTxOf issue anchors.completion.id) :
    (witness.graph (.stream trace memoryPlan)).observesBulkCompletion witness.mbarriers issue anchors.waited.id := by
  obtain ⟨state,active,primary,selected⟩:=actual_control_completed_phase profile trace complete witness constraints map rounds projected anchors
  have before:=actual_completion_before_wait profile trace complete witness constraints map rounds projected anchors
  have completionEpoch:=actual_control_epoch_prefix profile trace complete witness constraints map rounds projected anchors anchors.completion.index (by omega)
  have waitEpoch:=actual_control_epoch_prefix profile trace complete witness constraints map rounds projected anchors anchors.waited.index (by omega)
  refine ⟨anchors.completion.id,⟨6,128⟩,anchors.completion.index,anchors.waited.index,
    ⟨barrierAddress,.release,.cluster,.update (.completeTx map.transferBytes) none⟩,
    ⟨barrierAddress,.acquire,.cta,.wait ⟨.primary,.parity 0,true,none⟩⟩,
    ⟨.primary,.parity 0,true,none⟩,state,linked,anchors.completion.position,anchors.waited.position,before,
    anchors.completion.record _ _ _ _ rfl,anchors.waited.record _ _ _ _ rfl,rfl,rfl,active,
    completionEpoch.trans waitEpoch.symm,Or.inl ⟨rfl,?_⟩⟩
  exact selected.trans primary.symm

#print axioms actual_control_completed_phase
#print axioms actual_control_epoch_prefix
#print axioms actual_control_observes_bulk
end PTX.Model.Tests.TensorMapHistory
