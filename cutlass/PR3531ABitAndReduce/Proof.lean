import cutlass.PR3531ABitAndReduce.WitnessProof

namespace Cutlass.PR3531ABitAndReduce
open PTX.Model

/-- End-to-end source-level counterexample for `PR-3531-a` (pre-PR #3531):
decoding `BuggySource.module` yields a `KernelLaunch` with a `Consistent`,
`Complete` execution that violates `Post` on `N = 8` with byte `0x01`. -/
theorem source_buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory) (data : Nat → Byte8) (profile : MachineProfile)
      (launched : KernelLaunch),
      Pre p initial data ∧
      Source.decodeSourceLaunch BuggySource.module buggyAddressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      ∃ e : ObservedExecution launched,
        Consistent e ∧ e.execution.Complete ∧ ¬ Post p data e.observe := by
  obtain ⟨p, initial, data, profile, hpre, e, hcons, hcomp, hnot⟩ := buggy_counterexample
  exact ⟨p, initial, data, profile, buggyKernel p profile initial, hpre,
    buggy_source_launch_decoded p profile initial, e, hcons, hcomp, hnot⟩

/-- End-to-end source-level correctness and joint non-vacuity certificate for
`PR-3531-a` (post-PR #3531): decoding `FixedSource.module` yields a `KernelLaunch`
for which every `Consistent`, `Complete` execution computes the exact bit-level
AND reduction over arbitrary runtime bit count `p.nBits`, together with a
`Consistent`, `Complete` execution witnessing non-vacuity. -/
theorem source_fixed_certificate (p : Params) (initial : InitialMemory) (data : Nat → Byte8)
    (hpre : Pre p initial data) (profile : MachineProfile) :
    ∃ launched : KernelLaunch,
      Source.decodeSourceLaunch FixedSource.module fixedAddressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete → Post p data e.observe) ∧
      (∃ e : ObservedExecution launched, Consistent e ∧ e.execution.Complete) := by
  refine ⟨fixedKernel p profile initial, fixed_source_launch_decoded p profile initial, ?_, ?_⟩
  · exact fun e hcons hcomp => fixed_universal_correctness p initial data hpre profile e hcons hcomp
  · exact fixed_joint_nonvacuity p initial data hpre profile

end Cutlass.PR3531ABitAndReduce
