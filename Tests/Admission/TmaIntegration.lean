import Common.PTX.MemoryModel.Consistency
import Tests.Execution.TmaZeroFill

namespace PTX.Tests.TmaUnifiedAdmission
open PTX.Model

/-- Reuse the exact retained program and layout. No new async fixture,
relations, Observer or existence witness is constructed. -/
theorem data_kernel_admitted (profile : MachineProfile) :
    KernelAdmitted (TmaDataExecution.kernel profile) := by
  refine ⟨?_,?_,?_⟩
  · simp [TmaDataExecution.kernel,TmaDataExecution.geometry,LaunchGeometry.structuralValidity]
  · rfl
  · intro thread space address first second ha hb
    simp [TmaDataExecution.kernel,TmaDataExecution.memory,AddressModel.matchingWindows] at ha

theorem consumer_kernel_admitted (profile : MachineProfile) :
    KernelAdmitted (TmaConsumer.kernel profile) := by
  refine ⟨?_,?_,?_⟩
  · simp [TmaConsumer.kernel,TmaDataExecution.geometry,LaunchGeometry.structuralValidity]
  · rfl
  · intro thread space address first second ha hb
    simp [TmaConsumer.kernel,TmaConsumer.memory,TmaDataExecution.memory,AddressModel.matchingWindows] at ha

theorem retained_data_certificate_consistent (profile : MachineProfile) :
    Consistent (TmaDataExecution.observedExecution profile TmaDataExecution.initialBytes) :=
  (show ComponentConsistent (TmaDataExecution.observedExecution profile TmaDataExecution.initialBytes) from
    ⟨TmaDataExecution.candidateWitness profile,TmaDataExecution.actual_all_candidate_constraints profile⟩).to_consistent
      (data_kernel_admitted profile)

theorem retained_consumer_certificate_consistent (profile : MachineProfile) :
    Consistent (TmaConsumer.observedExecution profile 0 TmaConsumer.witnessValues) :=
  (show ComponentConsistent (TmaConsumer.observedExecution profile 0 TmaConsumer.witnessValues) from
    ⟨TmaConsumer.consumerWitness profile,TmaConsumer.consumer_all_candidate_constraints profile⟩).to_consistent
      (consumer_kernel_admitted profile)

/-- The old arbitrary-complete-candidate result is reused through the same
Consistent = admission + components relation, with all matching intact. -/
theorem retained_consumer_universal_output (profile : MachineProfile)
    (e : ObservedExecution (TmaConsumer.kernel profile))
    (complete : e.execution.Complete) (consistent : Consistent e) (i : Fin 8) :
    e.observe ⟨2,i.val⟩=.bits 0 :=
  TmaConsumer.ObservedValues.complete_component_observed_output_zero profile e complete consistent.components i

#print axioms data_kernel_admitted
#print axioms consumer_kernel_admitted
#print axioms retained_data_certificate_consistent
#print axioms retained_consumer_certificate_consistent
#print axioms retained_consumer_universal_output
end PTX.Tests.TmaUnifiedAdmission
