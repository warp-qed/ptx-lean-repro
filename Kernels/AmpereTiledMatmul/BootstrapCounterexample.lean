import Kernels.AmpereTiledMatmul.BootstrapComponentConsistent
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

theorem actual_observed_output_zero (profile : MachineProfile) :
    (observed profile).observe ⟨2,0⟩=.bits 0 := by
  have layout:=pre_buffer_layout params initial a b original_pre .c 0 (by decide)
  exact (observed profile).observe_allocated params.launch.device
    (BitVec.ofNat 64 ((params.pointer .c).toNat+0)) ⟨2,0⟩ layout

theorem expected_product_sixteen (row : Fin params.m.toNat) (col : Fin params.n.toNat) :
    product params a b row col=16 := by
  change (∑ _ : Fin 16,(1 : ℝ)*1)=16
  norm_num

/-- A diagnostic for the current public model and this independent PTX
program. It is not a counterexample to the author's unpublished artifact or
an assertion about execution on NVIDIA hardware. -/
theorem actual_not_post (profile : MachineProfile) :
    ¬Post params a b (observed profile).observe := by
  intro post
  have output:=post ⟨0,by decide⟩
  rw [actual_observed_output_zero profile] at output
  change SymbolicByte.bits 0=realBytes .f32
    (product params a b ⟨0,by decide⟩ ⟨0,by decide⟩) ⟨0,by decide⟩ at output
  rw [expected_product_sixteen] at output
  norm_num [realBytes] at output

theorem unified_model_counterexample (profile : MachineProfile) :
    Pre params initial a b ∧ Consistent (observed profile) ∧
      (observed profile).execution.Complete ∧
      ¬Post params a b (observed profile).observe :=
  ⟨original_pre,actual_consistent profile,observed_complete profile,actual_not_post profile⟩

theorem universal_correctness_blocked (profile : MachineProfile) :
    ¬(∀ e : ObservedExecution (kernel params profile initial),
      Consistent e → e.execution.Complete → Post params a b e.observe) := by
  intro correct
  exact actual_not_post profile
    (correct (observed profile) (actual_consistent profile) (observed_complete profile))

#print axioms actual_observed_output_zero
#print axioms expected_product_sixteen
#print axioms actual_not_post
#print axioms unified_model_counterexample
#print axioms universal_correctness_blocked
end AmpereTiledMatmul.ParameterDependencyForward
