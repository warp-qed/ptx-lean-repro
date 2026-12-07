import Frontend.Launch
import Kernels.HopperMatmulParam.PreProof
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
namespace HopperMatmulParam
open PTX.Model

theorem source_launch_decoded (p : Params) (profile : MachineProfile) (initial : InitialMemory) :
    Source.decodeSourceLaunch Kernels.HopperMatmulParam.Source.module parameterSymbols {}
      (geometry p) profile (memory p initial) initial=.ok (kernel p profile initial):=by
  apply Source.decodeSourceLaunch_of_checks (source:=checked)
  · exact source_module
  · simp [geometry,LaunchGeometry.structuralValidity]
  · exact Source.source_launch_unrestricted (geometry p)
  · rfl
  · rfl
  · rfl
  · rfl

end HopperMatmulParam
