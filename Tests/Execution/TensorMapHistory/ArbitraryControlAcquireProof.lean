import Tests.Execution.TensorMapHistory.ArbitraryControlPhaseProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The original protocol supplies an actual issuing operation for the real
complete-tx;its visibility is discharged using the same matching witness. -/
theorem accepted_actual_acquiring_completion (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    ∃ map rounds,map.valid ∧
      mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds ∧
      ∃ anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds,
        ∃ issue,map.transferBytes=16 ∧
          (witness.graph (.stream trace memoryPlan)).bulkCompleteTxOf issue anchors.completion.id ∧
          (witness.graph (.stream trace memoryPlan)).observesBulkCompletion witness.mbarriers issue anchors.waited.id ∧
          (witness.graph (.stream trace memoryPlan)).bulkReleaseCompletionInScope issue anchors.waited.id ∧
          ∀ effect,(witness.graph (.stream trace memoryPlan)).asyncEffectOf issue effect →
            ((witness.graph (.stream trace memoryPlan)).memory? effect).isSome →
            (witness.graph (.stream trace memoryPlan)).bulkAcquiringCompletion witness.mbarriers effect anchors.waited.id := by
  obtain ⟨map,rounds,valid,projected,⟨anchors⟩⟩:=accepted_actual_control_anchors profile trace complete witness constraints
  obtain ⟨issue,linked⟩:=constraints.bulkCompletion.provenance anchors.completion.id (consumerUnknownCompletion map)
    ⟨barrierAddress,.release,.cluster,.update (.completeTx map.transferBytes) none⟩ map.transferBytes
    anchors.completion.lookup (by simp [consumerUnknownCompletion,EventOrigin.asyncIdentity?]) rfl rfl
  have observed:=actual_control_observes_bulk profile trace complete witness constraints map rounds projected anchors issue linked
  have strong : (witness.graph (.stream trace memoryPlan)).strong anchors.completion.id anchors.waited.id := by
    exact ⟨_,_,anchors.completion.lookup,anchors.waited.lookup,
      ⟨Or.inr (Or.inr ⟨.cluster,.cta,rfl,rfl,rfl,rfl⟩),rfl⟩⟩
  have inScope : (witness.graph (.stream trace memoryPlan)).bulkReleaseCompletionInScope issue anchors.waited.id:=
    ⟨anchors.completion.id,linked,strong⟩
  refine ⟨map,rounds,valid,projected,anchors,issue,
    actual_control_transfer_budget profile trace complete witness constraints map rounds projected anchors,
    linked,observed,inScope,?_⟩
  intro effect actual memory
  exact ⟨issue,⟨barrierAddress,.acquire,.cta,.wait ⟨.primary,.parity 0,true,none⟩⟩,
    actual,memory,observed,inScope,anchors.waited.record _ _ _ _ rfl,rfl⟩

/-- Completion provenance fixes the issue identity,so an actual data effect
with that identity belongs to the same acquired copy. No expected map is used. -/
theorem actual_completion_issue_identity (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (map : TensorMap2D) (rounds : Nat)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds)
    (issue : Nat)
    (linked : (witness.graph (.stream trace memoryPlan)).bulkCompleteTxOf issue anchors.completion.id) :
    ∃ point record,(witness.graph (.stream trace memoryPlan)).asyncIssue? issue=some (point,record) ∧
      record.identity=⟨thread 1,6,0⟩ := by
  obtain ⟨_,_,_,_,_,_,_,⟨point,record,event,selected,lookup,identity⟩,_⟩:=linked
  have same:=Option.some.inj (lookup.symm.trans anchors.completion.lookup)
  subst event
  exact ⟨point,record,selected,(Option.some.inj identity).symm⟩

theorem actual_completion_data_effect (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (map : TensorMap2D) (rounds : Nat)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds)
    (issue : Nat)
    (linked : (witness.graph (.stream trace memoryPlan)).bulkCompleteTxOf issue anchors.completion.id)
    (id : Nat) (event : Event SymbolicByte)
    (actual : (witness.graph (.stream trace memoryPlan)).event? id=some event)
    (identity : event.origin.asyncIdentity?=some ⟨thread 1,6,0⟩) :
    (witness.graph (.stream trace memoryPlan)).asyncEffectOf issue id := by
  obtain ⟨point,record,selected,equal⟩:=actual_completion_issue_identity profile trace witness map rounds anchors issue linked
  exact ⟨point,record,event,selected,actual,by rw [equal];exact identity⟩

/-- One original Consistent witness establishes all actual completion
observation/acquire facts for arbitrary descriptor answers and polling. -/
theorem consistent_actual_acquiring_completion (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace memoryPlan)) :
    ∃ witness,CandidateConstraints (.stream trace memoryPlan) witness ∧
      ∃ map rounds,∃ anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds,
        ∃ issue,map.transferBytes=16 ∧
          (witness.graph (.stream trace memoryPlan)).bulkCompleteTxOf issue anchors.completion.id ∧
          (witness.graph (.stream trace memoryPlan)).observesBulkCompletion witness.mbarriers issue anchors.waited.id ∧
          ∀ effect,(witness.graph (.stream trace memoryPlan)).asyncEffectOf issue effect →
            ((witness.graph (.stream trace memoryPlan)).memory? effect).isSome →
            (witness.graph (.stream trace memoryPlan)).bulkAcquiringCompletion witness.mbarriers effect anchors.waited.id := by
  obtain ⟨witness,constraints⟩:=consistent.2
  obtain ⟨map,rounds,_,_,anchors,issue,budget,linked,observed,_,acquired⟩:=
    accepted_actual_acquiring_completion profile trace complete witness constraints
  exact ⟨witness,constraints,map,rounds,anchors,issue,budget,linked,observed,acquired⟩

#print axioms accepted_actual_acquiring_completion
#print axioms actual_completion_issue_identity
#print axioms actual_completion_data_effect
#print axioms consistent_actual_acquiring_completion
end PTX.Model.Tests.TensorMapHistory
