import Tests.Execution.TensorMapHistory.ConsumerObservedCorrectnessProof
import Tests.Execution.TensorMapHistory.ConsistencyProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- End-to-end functional contract of this literal two-stage history:
actual consumer registers and ALL allocated global bytes of final M.
Unallocated/private bytes are outside its observable output domain. -/
def HistoryFunctionalPost (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final) : Prop :=
  ConsumerRegistersPost profile first second trace ∧ HistoryGlobalPost first second final

/-- Original initialized inputs plus original Consistent/Complete imply
both actual loaded words and the actual final global output. All memory,
proxy,completion and admission constraints remain the original ones. -/
theorem consistent_complete_history_correct (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace memoryPlan)) :
    HistoryFunctionalPost profile first second trace := by
  obtain ⟨witness,constraints⟩:=consistent.2
  refine ⟨accepted_complete_consumer_registers profile first second trace complete witness constraints,?_⟩
  have terminal : trace.TerminalAligned:=consistent.1.2.2.2
  cases trace with
  | cons producer tail=>
    cases tail with
    | cons consumer remaining=>
      cases remaining
      have finalEqual : final=consumer.observe:=terminal.2.1 rfl
      have observed:=accepted_consumer_observed_post profile first second producer consumer witness complete constraints
      rcases observed with ⟨descriptor,oldTensor,newTensor⟩
      rw [finalEqual]
      refine ⟨?_,?_,?_⟩
      · intro index
        rw [consumer.observe_allocated 0 (descriptorSite index).address.offset ⟨0,index.val⟩ (descriptor_site_resolved 1 index)]
        exact descriptor index
      · intro index
        rw [consumer.observe_allocated 0 (oldTensorSite index).address.offset ⟨1,index.val⟩ (old_site_resolved 1 index)]
        exact oldTensor index
      · intro index
        rw [consumer.observe_allocated 0 (newTensorSite index).address.offset ⟨2,index.val⟩ (new_site_resolved 1 index)]
        exact newTensor index

/-- Reuse the EXISTING actual full Consistent/Complete witness. This adds no
new Oracle schedule,Observer witness or model constraint;the universal
functional result above now applies to that same admitted candidate. -/
theorem functional_joint_nonvacuity (profile : MachineProfile) (first second : BitVec 64) :
    ∃ final,∃ trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final,
      Consistent (.stream trace memoryPlan) ∧ trace.Complete ∧ HistoryFunctionalPost profile first second trace := by
  refine ⟨(consumerObserved profile first second).observe,history profile first second,
    actual_consistent profile first second,history_complete profile first second,?_⟩
  exact consistent_complete_history_correct profile first second (history profile first second)
    (history_complete profile first second) (actual_consistent profile first second)

#print axioms consistent_complete_history_correct
#print axioms functional_joint_nonvacuity
end PTX.Model.Tests.TensorMapHistory
