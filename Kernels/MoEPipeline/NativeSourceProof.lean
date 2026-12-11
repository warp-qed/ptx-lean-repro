import Kernels.MoERouting.NativeInputProof
import Kernels.MoEExperts.NativeInputProof
import Kernels.MoECombine.NativeInputProof
import Kernels.MoEPipeline.ConfigurationProof
namespace MoEPipeline.NativeInput
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- For arbitrary incoming images,the three actual host buffers decode to
exactly the launches used by the original common trace. No device input
adapter is rerun at an internal boundary. -/
def HostSourceLaunches (cfg : Config) (profile : MachineProfile) : Prop:=
  ∀ routeIncoming expertIncoming combineIncoming,
    Source.decodeNativeParameterSourceLaunch Kernels.MoERouting.Source.module MoERouting.parameterSymbols {}
      (MoERouting.geometry (routingParams cfg)) profile (MoERouting.memory (routingParams cfg))
      ((routing cfg profile).input routeIncoming) (MoERouting.NativeInput.hostBytes (routingParams cfg))=
      .ok ((routing cfg profile).launch routeIncoming) ∧
    Source.decodeNativeParameterSourceLaunch Kernels.MoEExperts.Source.module MoEExperts.parameterSymbols {}
      (MoEExperts.geometry (expertParams cfg)) profile (MoEExperts.memory (expertParams cfg))
      ((experts cfg profile).input expertIncoming) (MoEExperts.NativeInput.hostBytes (expertParams cfg))=
      .ok ((experts cfg profile).launch expertIncoming) ∧
    Source.decodeNativeParameterSourceLaunch Kernels.MoECombine.Source.module MoECombine.parameterSymbols {}
      (MoECombine.geometry (combineParams cfg)) profile (MoECombine.memory (combineParams cfg))
      ((combine cfg profile).input combineIncoming) (MoECombine.NativeInput.hostBytes (combineParams cfg))=
      .ok ((combine cfg profile).launch combineIncoming)

theorem host_source_launches (cfg : Config) (profile : MachineProfile) (valid : cfg.Valid) :
    HostSourceLaunches cfg profile := by
  intro routeIncoming expertIncoming combineIncoming
  refine ⟨?_,?_,?_⟩
  · simpa only [routing_launch] using
      MoERouting.NativeInput.native_source_launch_decoded (routingParams cfg) profile
        ((routing cfg profile).input routeIncoming) valid.routingGeometry
  · simpa only [experts_launch] using
      MoEExperts.NativeInput.native_source_launch_decoded (expertParams cfg) profile
        ((experts cfg profile).input expertIncoming) valid.expertGeometry
  · simpa only [combine_launch] using
      MoECombine.NativeInput.native_source_launch_decoded (combineParams cfg) profile
        ((combine cfg profile).input combineIncoming) valid.combineGeometry

#print axioms host_source_launches
end
end MoEPipeline.NativeInput
