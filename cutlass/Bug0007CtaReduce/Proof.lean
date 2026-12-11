import cutlass.Bug0007CtaReduce.BuggyCounterexampleProof
import cutlass.Bug0007CtaReduce.FixedCorrectnessProof
import cutlass.Bug0007CtaReduce.FixedNonvacuityProof

namespace Cutlass.Bug0007CtaReduce
open PTX.Model

/-- End-to-end source-level counterexample for `BUG-0007` (pre-PR #3600):
decoding `BuggySource.module` yields a `KernelLaunch` with a `Consistent`,
`Complete` execution that violates `Post` on inputs satisfying `Pre`. -/
theorem source_buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ) (profile : MachineProfile)
      (launched : KernelLaunch),
      Pre p initial a0 a1 ∧
      Source.decodeSourceLaunch BuggySource.module addressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      ∃ e : ObservedExecution launched,
        Consistent e ∧ e.execution.Complete ∧ ¬ Post a0 a1 e.observed := by
  obtain ⟨p, initial, a0, a1, profile, hpre, e, hcons, hcomp, hnot⟩ := buggy_counterexample
  exact ⟨p, initial, a0, a1, profile, buggyKernel p profile initial, hpre,
    buggy_source_launch_decoded p profile initial, e, hcons, hcomp, hnot⟩

/-- End-to-end source-level correctness and joint non-vacuity certificate for
`BUG-0007` (post-PR #3600): decoding `FixedSource.module` yields a `KernelLaunch`
for which every `Consistent`, `Complete` execution satisfies `Post`, together
with a `Consistent`, `Complete` execution witnessing non-vacuity. -/
theorem source_fixed_certificate (p : Params) (initial : InitialMemory) (a0 a1 : Tid → ℝ)
    (hpre : Pre p initial a0 a1) (profile : MachineProfile) :
    ∃ launched : KernelLaunch,
      Source.decodeSourceLaunch FixedSource.module addressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete → Post a0 a1 e.observe) ∧
      (∃ e : ObservedExecution launched, Consistent e ∧ e.execution.Complete) := by
  refine ⟨fixedKernel p profile initial, fixed_source_launch_decoded p profile initial, ?_, ?_⟩
  · exact fun e hcons hcomp => fixed_universal_correctness p initial a0 a1 hpre profile e hcons hcomp
  · exact fixed_joint_nonvacuity p initial a0 a1 hpre profile

end Cutlass.Bug0007CtaReduce
