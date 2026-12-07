import Frontend.Launch
import Kernels.SimpleMegakernel.ModuleAdmissionProof
import Kernels.SimpleMegakernel.Proof
set_option maxRecDepth 32768
namespace SimpleMegakernel.Unified
open PTX.Model
namespace ModuleAdmission

/-- The complete source check constructs precisely the launch used by the
existing correctness and existence proofs, for every host input and profile. -/
theorem source_launch_decoded (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    Source.decodeSourceLaunch Kernels.SimpleMegakernel.Source.module parameterSymbols {}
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

/-- Source construction retains both possible atomic ticket orders; the
existing universal theorem and joint witness use the original unmodified Pre. -/
theorem source_correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (pre : Pre p initial) :
    ∃ launched : KernelLaunch,
      Source.decodeSourceLaunch Kernels.SimpleMegakernel.Source.module parameterSymbols {}
        geometry profile (memory p) initial=.ok launched ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete → Post e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete):=by
  refine ⟨kernel p profile initial,source_launch_decoded p profile initial,?_,?_⟩
  · exact fun e consistent complete=>universal_correctness p profile initial pre e consistent complete
  · exact joint_nonvacuity p profile initial pre

theorem source_pre_satisfiable (profile : MachineProfile) :
    ∃ p initial,Pre p initial ∧
      Source.decodeSourceLaunch Kernels.SimpleMegakernel.Source.module parameterSymbols {}
        geometry profile (memory p) initial=.ok (kernel p profile initial):=by
  obtain ⟨p,initial,pre⟩:=pre_satisfiable
  exact ⟨p,initial,pre,source_launch_decoded p profile initial⟩
end ModuleAdmission
end SimpleMegakernel.Unified
