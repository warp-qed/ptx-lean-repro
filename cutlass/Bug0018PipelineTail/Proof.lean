import cutlass.Bug0018PipelineTail.BuggyWitnessProof

namespace Cutlass.Bug0018PipelineTail
open PTX.Model

/-- Source-decoded buggy counterexample certificate for `BUG-0018` (pre-PR `#2275`). -/
theorem source_buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory) (A : Fin 16 → Word32)
      (profile : MachineProfile) (k : KernelLaunch),
      Source.decodeSourceLaunch BuggySource.module addressSymbols {}
        geometry profile (memory p) initial = .ok k ∧
      Pre p initial A ∧
      ∃ e : ObservedExecution k,
        Consistent e ∧ e.execution.Complete ∧ ¬ Post p A e.observe := by
  obtain ⟨p, initial, A, profile, hpre, e, hcons, hcomp, hnot⟩ := buggy_counterexample
  exact ⟨p, initial, A, profile, buggyKernel p profile initial,
    buggy_source_launch_decoded p profile initial, hpre, e, hcons, hcomp, hnot⟩

/-- Source-decoded universal correctness + non-vacuity certificate for `BUG-0018` (post-PR `#2275`). -/
theorem source_fixed_certificate (p : Params) (initial : InitialMemory)
    (A : Fin 16 → Word32) (hpre : Pre p initial A) (profile : MachineProfile) :
    ∃ k : KernelLaunch,
      Source.decodeSourceLaunch FixedSource.module addressSymbols {}
        geometry profile (memory p) initial = .ok k ∧
      (∀ e : ObservedExecution k, Consistent e → e.execution.Complete → Post p A e.observe) ∧
      (∃ e : ObservedExecution k, Consistent e ∧ e.execution.Complete) := by
  refine ⟨fixedKernel p profile initial, fixed_source_launch_decoded p profile initial, ?_, ?_⟩
  · intro e hcons hcomp
    exact fixed_universal_correctness p initial A hpre profile e hcons hcomp
  · exact fixed_joint_nonvacuity p initial A hpre profile

end Cutlass.Bug0018PipelineTail
