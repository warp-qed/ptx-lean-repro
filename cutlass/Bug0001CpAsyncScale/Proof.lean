import cutlass.Bug0001CpAsyncScale.WitnessProof

namespace Cutlass.Bug0001CpAsyncScale
open PTX.Model

/-- End-to-end source-level counterexample for `BUG-0001` (pre-PR `#3816`):
decoding `BuggySource.module` yields a `KernelLaunch` with a `Complete`,
`Consistent` execution where unconditional `cp.async` by threads 2 and 3 overwrites
the preserved `smem[2..3]` slots with `stage0[2..3]`, violating `Post`. -/
theorem source_buggy_counterexample (profile : MachineProfile) :
    ∃ (p : Params) (initial : InitialMemory) (s0 prevSmem : Fin 4 → Word32) (launched : KernelLaunch),
      Pre p initial s0 prevSmem ∧
      Source.decodeSourceLaunch BuggySource.module addressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      ∃ e : ObservedExecution launched,
        e.execution.Complete ∧ Consistent e ∧ ¬ Post s0 prevSmem e.observe := by
  obtain ⟨p, initial, s0, prevSmem, e, hpre, hcomp, hcons, hnot⟩ := buggy_counterexample profile
  exact ⟨p, initial, s0, prevSmem, buggyKernel p profile initial, hpre,
    buggy_source_launch_decoded p profile initial, e, hcomp, hcons, hnot⟩

/-- End-to-end source-level correctness and joint non-vacuity certificate for
`BUG-0001` (post-PR `#3816`): decoding `FixedSource.module` yields a `KernelLaunch`
for which every `Consistent`, `Complete` execution publishes `s0[0..1]` via guarded
`cp.async` + `commit_group` + `wait_group 0` + `bar.sync 0` while preserving
`prevSmem[2..3]`, together with a `Complete`, `Consistent` execution witnessing non-vacuity. -/
theorem source_fixed_certificate (p : Params) (initial : InitialMemory)
    (s0 prevSmem : Fin 4 → Word32) (hpre : Pre p initial s0 prevSmem) (profile : MachineProfile) :
    ∃ launched : KernelLaunch,
      Source.decodeSourceLaunch FixedSource.module addressSymbols {}
        geometry profile (memory p) initial = .ok launched ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete → Post s0 prevSmem e.observe) ∧
      (∃ e : ObservedExecution launched, e.execution.Complete ∧ Consistent e ∧ Post s0 prevSmem e.observe) := by
  refine ⟨fixedKernel p profile initial, fixed_source_launch_decoded p profile initial, ?_, ?_⟩
  · exact fun e hcons hcomp => fixed_universal_correctness p initial s0 prevSmem hpre profile e hcons hcomp
  · exact fixed_joint_nonvacuity p initial s0 prevSmem hpre profile

end Cutlass.Bug0001CpAsyncScale
