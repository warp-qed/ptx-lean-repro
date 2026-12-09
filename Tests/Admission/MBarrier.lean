import Common.PTX.MemoryModel.Consistency
import Tests.MemoryModel.MBarrierForms

namespace PTX.Tests.MBarrierUnifiedAdmission
open PTX.Model
open PTX.Tests.MBarrierForms

/-- Reuse existing explicit-form obligations at the unified gate. These do
not introduce an async program, graph, observer or existence witness. -/
theorem relaxed_completion_forms_admitted :
    foundationOpcodeReason 1 (.mbarrier (explicitCompletion .relaxed .cta))=none ∧
    foundationOpcodeReason 1 (.mbarrier (explicitCompletion .relaxed .cluster))=none :=
  ⟨(foundation_mbarrier_admitted_iff 1 _).mpr explicit_complete_tx_relaxed_cta_valid,
    (foundation_mbarrier_admitted_iff 1 _).mpr explicit_complete_tx_relaxed_cluster_valid⟩

theorem explicit_release_completion_rejected :
    foundationOpcodeReason 1 (.mbarrier (explicitCompletion .release .cluster))≠none :=
  fun accepted=>explicit_complete_tx_release_invalid
    ((foundation_mbarrier_admitted_iff 1 _).mp accepted)

theorem explicit_gpu_scope_rejected :
    foundationOpcodeReason 1 (.mbarrier (explicitCompletion .relaxed .gpu))≠none :=
  fun accepted=>explicit_complete_tx_gpu_scope_invalid
    ((foundation_mbarrier_admitted_iff 1 _).mp accepted)

theorem existing_initialization_and_noComplete_forms_admitted :
    foundationOpcodeReason 1 (.mbarrier (initSpec .cta .generic))=none ∧
    foundationOpcodeReason 1 (.mbarrier (noCompleteArrival .release .cta .sharedCTA))=none :=
  ⟨(foundation_mbarrier_admitted_iff 1 _).mpr initialize_generic_local_form_valid,
    (foundation_mbarrier_admitted_iff 1 _).mpr noComplete_release_cta_valid⟩

theorem invalid_noComplete_expectTx_rejected :
    foundationOpcodeReason 1 (.mbarrier (noCompleteArrival .release .cta .sharedCTA
      (some (.immediate (.bits 32 16)))))≠none :=
  fun accepted=>noComplete_expect_tx_combination_invalid
    ((foundation_mbarrier_admitted_iff 1 _).mp accepted)

theorem existing_conditional_and_report_wait_forms_admitted :
    foundationOpcodeReason 1 (.mbarrier (waitSpec .sharedCTA .conditional true))=none ∧
    foundationOpcodeReason 1 (.mbarrier (waitSpec .sharedCTA .primary true (some (1,2))))=none :=
  ⟨(foundation_mbarrier_admitted_iff 1 _).mpr conditional_parity_wait_valid,
    (foundation_mbarrier_admitted_iff 1 _).mpr primary_wait_with_report_valid⟩

theorem conditional_wait_without_parity_rejected :
    foundationOpcodeReason 1 (.mbarrier (waitSpec .sharedCTA .conditional false))≠none :=
  fun accepted=>conditional_wait_requires_parity
    ((foundation_mbarrier_admitted_iff 1 _).mp accepted)

#print axioms relaxed_completion_forms_admitted
#print axioms explicit_release_completion_rejected
#print axioms explicit_gpu_scope_rejected
#print axioms existing_initialization_and_noComplete_forms_admitted
#print axioms invalid_noComplete_expectTx_rejected
#print axioms existing_conditional_and_report_wait_forms_admitted
#print axioms conditional_wait_without_parity_rejected
end PTX.Tests.MBarrierUnifiedAdmission
