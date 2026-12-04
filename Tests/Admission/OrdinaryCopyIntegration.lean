import Tests.Execution.CpAsyncSynchronizedCorrectness

namespace PTX.Tests.OrdinaryCopyUnifiedAdmission
open PTX.Model

/-- Admission only: reuse the retained program, geometry and finite layout. -/
theorem weak_kernel_admitted (profile : MachineProfile) :
    KernelAdmitted (CpAsyncWeakExecution.kernel profile) := by
  refine ⟨?_,?_,?_⟩
  · simp [CpAsyncWeakExecution.kernel,CpAsyncWeakExecution.geometry,
      LaunchGeometry.structuralValidity]
  · rfl
  · intro thread space address first second ha hb
    simp [CpAsyncWeakExecution.kernel,CpAsyncWeakExecution.memory,
      AddressModel.matchingWindows] at ha

theorem synchronized_kernel_admitted (profile : MachineProfile) :
    KernelAdmitted (CpAsyncSynchronizedExecution.kernel profile) := by
  refine ⟨?_,?_,?_⟩
  · simp [CpAsyncSynchronizedExecution.kernel,CpAsyncWeakExecution.geometry,
      LaunchGeometry.structuralValidity]
  · rfl
  · intro thread space address first second ha hb
    simp [CpAsyncSynchronizedExecution.kernel,CpAsyncWeakExecution.memory,
      AddressModel.matchingWindows] at ha

/-- No new graph, Observer, relations or existence witness: lift the exact
retained component certificate through the common admission boundary. -/
theorem weak_retained_witness_consistent (profile : MachineProfile) :
    Consistent (CpAsyncWeakExecution.observedExecution profile) :=
  (show ComponentConsistent (CpAsyncWeakExecution.observedExecution profile) from
    ⟨CpAsyncWeakExecution.witness profile,CpAsyncWeakExecution.all_candidate_constraints profile⟩).to_consistent
    (weak_kernel_admitted profile)

theorem synchronized_retained_witness_consistent (profile : MachineProfile) :
    Consistent (CpAsyncSynchronizedExecution.observedExecution profile) :=
  (show ComponentConsistent (CpAsyncSynchronizedExecution.observedExecution profile) from
    ⟨CpAsyncSynchronizedExecution.witness profile,
      CpAsyncSynchronizedExecution.all_candidate_constraints profile⟩).to_consistent
    (synchronized_kernel_admitted profile)

/-- Reuse the existing universal theorem over arbitrary finite complete
candidates and legal observation domains; do not change its fixed input. -/
theorem synchronized_universal_correctness (profile : MachineProfile)
    (e : ObservedExecution (CpAsyncSynchronizedExecution.kernel profile))
    (complete : e.execution.Complete) (consistent : Consistent e) (i : Fin 8) :
    e.observe ⟨2,i.val⟩=CpAsyncWeakExecution.inputBytes i ∧
      e.observe ⟨0,i.val⟩=CpAsyncWeakExecution.initialBytes ⟨0,i.val⟩ :=
  ⟨CpAsyncSynchronizedExecution.UnknownOracle.complete_component_observed_output_zero
      profile e complete consistent.components i,
    CpAsyncSynchronizedExecution.UnknownOracle.complete_component_input_frame
      profile e complete consistent.components i⟩

theorem copy_read_completion_rejected :
    foundationOpcodeReason 1 (.asyncWait ⟨.copy,0,.read⟩)≠none := by decide

/-- The former temporary rejection becomes acceptance after generic bulk-group integration. -/
theorem bulk_group_commit_admitted :
    foundationOpcodeReason 1 (.asyncCommit .bulkCopy)=none := rfl

#print axioms weak_kernel_admitted
#print axioms synchronized_kernel_admitted
#print axioms weak_retained_witness_consistent
#print axioms synchronized_retained_witness_consistent
#print axioms synchronized_universal_correctness
#print axioms copy_read_completion_rejected
#print axioms bulk_group_commit_admitted
end PTX.Tests.OrdinaryCopyUnifiedAdmission
