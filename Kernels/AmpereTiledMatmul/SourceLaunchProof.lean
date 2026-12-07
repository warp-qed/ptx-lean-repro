import Frontend.Launch
import Kernels.AmpereTiledMatmul.ModuleAdmissionProof
set_option maxRecDepth 32768
namespace AmpereTiledMatmul
open PTX.Model
namespace ModuleAdmission

/-- Source construction yields the SAME kernel for any structurally valid
launch. Geometry validity is already an obligation of the original Pre and
common KernelAdmitted, not an added memory/result assumption. -/
theorem source_launch_decoded (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (valid : (geometry p).structuralValidity) :
    Source.decodeSourceLaunch Kernels.AmpereTiledMatmul.Source.module parameterSymbols ⟨some .f16⟩
      (geometry p) profile (memory p) initial=.ok (kernel p profile initial):=by
  apply Source.decodeSourceLaunch_of_checks (source:=checked)
  · exact module_decoded
  · exact valid
  · exact source_launch_compatible p
  · rfl
  · rfl
  · rfl
  · rfl

theorem source_launch_of_admitted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (admitted : KernelAdmitted (kernel p profile initial)) :
    Source.decodeSourceLaunch Kernels.AmpereTiledMatmul.Source.module parameterSymbols ⟨some .f16⟩
      (geometry p) profile (memory p) initial=.ok (kernel p profile initial):=
  source_launch_decoded p profile initial admitted.geometry
end ModuleAdmission
end AmpereTiledMatmul
