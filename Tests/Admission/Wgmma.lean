import Common.Proof
namespace PTX.Tests.WgmmaAdmission
open PTX.Model
theorem wgmma_wait_gate_keeps_supported_range :
    foundationWgmmaWaitForm ⟨.wgmma,7,.full⟩=true ∧
    foundationWgmmaWaitForm ⟨.wgmma,8,.full⟩=false ∧
    foundationWgmmaWaitForm ⟨.wgmma,0,.read⟩=false ∧
    foundationWgmmaWaitForm ⟨.bulkCopy,0,.full⟩=false := by decide

theorem wgmma_special_scale_rejected (spec : WgmmaInstruction) :
    foundationWgmmaForm {spec with scaleD:=.special .tidX}=false := by
  simp [foundationWgmmaForm]

#print axioms wgmma_wait_gate_keeps_supported_range
#print axioms wgmma_special_scale_rejected

theorem unreachable_supported_wgmma_fence_admitted :
    checkFoundationProgram [⟨none,.scalar .exit⟩,⟨none,.wgmmaFence⟩]=.ok () := rfl
#print axioms unreachable_supported_wgmma_fence_admitted
end PTX.Tests.WgmmaAdmission
