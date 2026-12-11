import Tests.Execution.TensorMapHistory.ArbitraryControlStepSourceProof
import Common.Proof.Execution.Collectives.MBarrierSingleTransferRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def oneArrivalCounts : MBarrierCounts:=⟨.v0,0,0,1,1,0,false,0⟩

/-- Actual intervals may erase only proven wait transitions;the original
object states,selected phases and update locations remain unchanged. -/
theorem actual_control_wait_gap (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds)
    (first last : Nat) (ordered : first≤last)
    (bound : last≤(witness.mbarriers.history ⟨6,128⟩).length)
    (noUpdate : ∀ index,first ≤ index → index < last →
      index≠anchors.initialized.index ∧ index≠anchors.arrival.index ∧
      index≠anchors.completion.index ∧ index≠anchors.invalidation.index) :
    witness.mbarriers.state ⟨6,128⟩ last=witness.mbarriers.state ⟨6,128⟩ first := by
  apply ExecutionGraph.MBarrierProtocol.wait_interval_state _ _ constraints.mbarriers ⟨6,128⟩ first last ordered bound
  intro index lower upper id record position found
  have excluded:=noUpdate index lower upper
  rcases actual_control_entry_cases profile trace complete witness constraints map rounds projected anchors index id record position found with
    ⟨same,_⟩ | ⟨same,_⟩ | ⟨same,_⟩ | ⟨same,_⟩ | wait
  · exact False.elim (excluded.1 same)
  · exact False.elim (excluded.2.1 same)
  · exact False.elim (excluded.2.2.1 same)
  · exact False.elim (excluded.2.2.2 same)
  · exact wait

theorem actual_control_initialized_life (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds) :
    witness.mbarriers.state ⟨6,128⟩ 1=⟨0,some oneArrivalCounts,fun _=>none⟩ := by
  have zero:=actual_control_initial_index_zero profile trace complete witness constraints map rounds projected anchors
  have record:=anchors.initialized.record _ _ _ ⟨barrierAddress,.relaxed,.cta,.initialize .v0 1⟩ rfl
  have step:=constraints.mbarriers.transition ⟨6,128⟩ anchors.initialized.index anchors.initialized.id _ anchors.initialized.position record
  rw [zero,constraints.mbarriers.initial] at step
  have known : MBarrierLife.initial.apply (witness.mbarriers.selectedPhase anchors.initialized.id)
      (.initialize .v0 1)=.ok ⟨0,some oneArrivalCounts,fun _=>none⟩:=rfl
  exact Except.ok.inj (step.symm.trans known)

/-- Extract the original successful update between two REAL matching states. -/
theorem ActualControlAnchor.update_counts (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (event : Event SymbolicByte)
    (anchor : ActualControlAnchor graph matching event) (rules : graph.MBarrierProtocol matching)
    (record : MBarrierRecord) (kind : event.kind=.mbarrier record)
    (operation : MBarrierCountUpdate) (token : Option (BitVec 64))
    (update : record.operation=.update operation token) (before : MBarrierCounts)
    (active : (matching.state ⟨6,128⟩ anchor.index).active=some before) :
    ∃ after,before.update operation=.ok after ∧
      (matching.state ⟨6,128⟩ (anchor.index+1)).active=some after := by
  have found:=anchor.record graph matching event record kind
  have transition:=rules.transition ⟨6,128⟩ anchor.index anchor.id record anchor.position found
  rw [update] at transition
  obtain ⟨state,result,current,changed,new⟩:=MBarrierLife.apply_update_data _ _ _ operation token transition
  have equal:=Option.some.inj (current.symm.trans active)
  subst state
  exact ⟨result,changed,new⟩

/-- The ACTUAL successful primary wait fixes a preceding phase. Its natural
phase is extracted from the original witness,never assumed to be zero. -/
theorem ActualControlAnchors.successful_wait_counts (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (map : TensorMap2D) (rounds : Nat)
    (anchors : ActualControlAnchors graph matching map rounds) (rules : graph.MBarrierProtocol matching) :
    ∃ state,(matching.state ⟨6,128⟩ anchors.waited.index).active=some state ∧
      matching.selectedPhase anchors.waited.id+1=state.primary := by
  have found:=anchors.waited.record graph matching _
    ⟨barrierAddress,.acquire,.cta,.wait ⟨.primary,.parity 0,true,none⟩⟩ rfl
  have transition:=rules.transition ⟨6,128⟩ anchors.waited.index anchors.waited.id _ anchors.waited.position found
  obtain ⟨state,active,checked,_⟩:=MBarrierLife.apply_wait_state _ _ _ ⟨.primary,.parity 0,true,none⟩ transition
  exact ⟨state,active,MBarrierLife.successful_primary_wait_precedes_current _ state _ _ rfl rfl checked⟩

#print axioms actual_control_wait_gap
#print axioms actual_control_initialized_life
#print axioms ActualControlAnchor.update_counts
#print axioms ActualControlAnchors.successful_wait_counts
end PTX.Model.Tests.TensorMapHistory
