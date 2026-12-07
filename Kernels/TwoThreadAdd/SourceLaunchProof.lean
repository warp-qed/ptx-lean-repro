import Frontend.Launch
import Kernels.TwoThreadAdd.ModuleAdmissionProof
import Kernels.TwoThreadAdd.Proof
set_option maxRecDepth 32768
namespace TwoThreadAdd.Unified
open PTX.Model
namespace ModuleAdmission

/-- The complete source check constructs precisely the launch used by the
existing correctness and existence proofs, for every host input and profile. -/
theorem source_launch_decoded (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    Source.decodeSourceLaunch Kernels.TwoThreadAdd.Source.module parameterSymbols {}
      geometry profile (memory p) initial=.ok (kernel p profile initial):=by
  apply Source.decodeSourceLaunch_of_checks
    (source:=checked)
  · exact module_decoded
  · simp [geometry,LaunchGeometry.structuralValidity]
  · exact source_launch_compatible
  · rfl
  · rfl
  · rfl
  · rfl

/-- The original Pre yields correctness of EVERY consistent complete
execution AND a joint witness for the actual source-constructed launch. -/
theorem source_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a b : Tid → Word) (pre : Pre p initial a b) :
    ∃ launched : KernelLaunch,
      Source.decodeSourceLaunch Kernels.TwoThreadAdd.Source.module parameterSymbols {}
        geometry profile (memory p) initial=.ok launched ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete → Post a b e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete):=by
  refine ⟨kernel p profile initial,source_launch_decoded p profile initial,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile initial a b pre e consistent complete
  · exact joint_nonvacuity p profile initial a b pre

theorem source_pre_satisfiable (profile : MachineProfile) (a b : Tid → Word) :
    ∃ p initial,Pre p initial a b ∧
      Source.decodeSourceLaunch Kernels.TwoThreadAdd.Source.module parameterSymbols {}
        geometry profile (memory p) initial=.ok (kernel p profile initial):=by
  obtain ⟨p,initial,pre⟩:=pre_satisfiable a b
  exact ⟨p,initial,pre,source_launch_decoded p profile initial⟩
end ModuleAdmission
end TwoThreadAdd.Unified
