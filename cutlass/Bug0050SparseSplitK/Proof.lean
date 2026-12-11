import cutlass.Bug0050SparseSplitK.WitnessProof

namespace Cutlass.Bug0050SparseSplitK
open PTX.Model

/-- Source-decoded buggy counterexample certificate for `BUG-0050` (pre-PR `#3625`). -/
theorem source_buggy_counterexample :
    ∃ (p : Params) (initial : InitialMemory)
      (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32) (cInit : Word32)
      (profile : MachineProfile) (k : KernelLaunch),
      Source.decodeSourceLaunch BuggySource.module buggyAddressSymbols {}
        geometry profile (memory p) initial = .ok k ∧
      Pre p initial A B E cInit ∧
      ∃ e : ObservedExecution k,
        Consistent e ∧ e.execution.Complete ∧ ¬ Post A B E cInit e.observe := by
  obtain ⟨p, initial, A, B, E, cInit, profile, hpre, e, hcons, hcomp, hnot⟩ := buggy_counterexample
  exact ⟨p, initial, A, B, E, cInit, profile, buggyKernel p profile initial,
    buggy_source_launch_decoded p profile initial, hpre, e, hcons, hcomp, hnot⟩

/-- Source-decoded universal correctness + non-vacuity certificate for `BUG-0050` (post-PR `#3625`). -/
theorem source_fixed_certificate (p : Params) (initial : InitialMemory)
    (A : Fin 4 → Word32) (B : Fin 8 → Word32) (E : Fin 16 → Word32) (cInit : Word32)
    (hpre : Pre p initial A B E cInit) (profile : MachineProfile) :
    ∃ k : KernelLaunch,
      Source.decodeSourceLaunch FixedSource.module fixedAddressSymbols {}
        geometry profile (memory p) initial = .ok k ∧
      (∀ e : ObservedExecution k, Consistent e → e.execution.Complete → Post A B E cInit e.observe) ∧
      (∃ e : ObservedExecution k, Consistent e ∧ e.execution.Complete) := by
  refine ⟨fixedKernel p profile initial, fixed_source_launch_decoded p profile initial, ?_, ?_⟩
  · intro e hcons hcomp
    exact fixed_universal_correctness p initial A B E cInit hpre profile e hcons hcomp
  · exact fixed_joint_nonvacuity p initial A B E cInit hpre profile

end Cutlass.Bug0050SparseSplitK
