import cutlass.Bug0024RmsNormOffset.WitnessProof

namespace Cutlass.Bug0024RmsNormOffset
open PTX.Model

/-- End-to-end source-level counterexample for `BUG-0024` (pre-PR #3926):
decoding `BuggySource.module` yields a `KernelLaunch` with a `Complete`,
`Consistent` execution on `rowsPerBlock = 2, N = 0x80000000` where CTA 1's
32-bit `(bidx * rowsPerBlock) * N` offset wraps to `0` and violates `Post`. -/
theorem source_buggy_counterexample (profile : MachineProfile) :
    ∃ (p : Params) (initial : InitialMemory) (x : Cta → Lane → ℝ) (launched : KernelLaunch),
      Pre p initial x ∧
      Source.decodeSourceLaunch BuggySource.module addressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      ∃ e : ObservedExecution launched,
        e.execution.Complete ∧ Consistent e ∧ ¬ Post x e.observe := by
  obtain ⟨p, initial, x, hpre, e, hcomp, hcons, hnot⟩ := buggy_counterexample profile
  exact ⟨p, initial, x, buggyKernel p profile initial, hpre,
    buggy_source_launch_decoded p profile initial, e, hcomp, hcons, hnot⟩

/-- End-to-end source-level correctness and joint non-vacuity certificate for
`BUG-0024` (post-PR #3926): decoding `FixedSource.module` yields a `KernelLaunch`
for which every `Consistent`, `Complete` execution computes the exact warp-reduced
RMSNorm output for both CTAs and both lanes, together with a `Complete`, `Consistent`
execution witnessing non-vacuity. -/
theorem source_fixed_certificate (p : Params) (initial : InitialMemory) (x : Cta → Lane → ℝ)
    (hpre : Pre p initial x) (profile : MachineProfile) :
    ∃ launched : KernelLaunch,
      Source.decodeSourceLaunch FixedSource.module addressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete → Post x e.observe) ∧
      (∃ e : ObservedExecution launched, e.execution.Complete ∧ Consistent e ∧ Post x e.observe) := by
  refine ⟨fixedKernel p profile initial, fixed_source_launch_decoded p profile initial, ?_, ?_⟩
  · exact fun e hcons hcomp => fixed_universal_correctness p initial x hpre profile e hcons hcomp
  · exact fixed_joint_nonvacuity p initial x hpre profile

end Cutlass.Bug0024RmsNormOffset
