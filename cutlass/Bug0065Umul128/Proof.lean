import cutlass.Bug0065Umul128.WitnessProof

namespace Cutlass.Bug0065Umul128
open PTX.Model

/-- End-to-end source-level counterexample for `BUG-0065` (pre-PR #3520):
decoding `BuggySource.module` yields a `KernelLaunch` with a `Consistent`,
`Complete` execution that violates `Post` on `0xffffffff * 0x100000000`. -/
theorem source_buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory) (a b : Word64) (profile : MachineProfile)
      (launched : KernelLaunch),
      Pre p initial a b ∧
      Source.decodeSourceLaunch BuggySource.module addressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      ∃ e : ObservedExecution launched,
        Consistent e ∧ e.execution.Complete ∧ ¬ Post a b e.observe := by
  obtain ⟨p, initial, a, b, profile, hpre, e, hcons, hcomp, hnot⟩ := buggy_counterexample
  exact ⟨p, initial, a, b, profile, buggyKernel p profile initial, hpre,
    buggy_source_launch_decoded p profile initial, e, hcons, hcomp, hnot⟩

/-- End-to-end source-level correctness and joint non-vacuity certificate for
`BUG-0065` (post-PR #3520): decoding `FixedSource.module` yields a `KernelLaunch`
for which every `Consistent`, `Complete` execution computes the exact 128-bit
unsigned product `hi * 2^64 + lo = a * b`, together with a `Consistent`,
`Complete` execution witnessing non-vacuity. -/
theorem source_fixed_certificate (p : Params) (initial : InitialMemory) (a b : Word64)
    (hpre : Pre p initial a b) (profile : MachineProfile) :
    ∃ launched : KernelLaunch,
      Source.decodeSourceLaunch FixedSource.module addressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete → Post a b e.observe) ∧
      (∃ e : ObservedExecution launched, Consistent e ∧ e.execution.Complete) := by
  refine ⟨fixedKernel p profile initial, fixed_source_launch_decoded p profile initial, ?_, ?_⟩
  · exact fun e hcons hcomp => fixed_universal_correctness p initial a b hpre profile e hcons hcomp
  · exact fixed_joint_nonvacuity p initial a b hpre profile

end Cutlass.Bug0065Umul128
