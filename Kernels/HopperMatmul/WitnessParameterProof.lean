import Kernels.HopperMatmul.DirectParameterProof
import Kernels.HopperMatmul.ThreadHeaderProof
namespace HopperMatmul.Witness
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem actual_parameter_words (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    (runState p profile thread O 4).registers 20=some (.bits 64 p.mapA) ∧
    (runState p profile thread O 4).registers 21=some (.bits 64 p.mapB) ∧
    (runState p profile thread O 4).registers 22=some (.bits 64 p.c) ∧
    (runState p profile thread O 4).registers 4=some (.bits 32 p.slices) :=
  ⟨actual_parameter_register p profile thread O 0,
    actual_parameter_register p profile thread O 1,
    actual_parameter_register p profile thread O 2,
    actual_parameter_register p profile thread O 3⟩

theorem actual_header (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) :
    runState p profile thread O 7=
      afterProducerGuard p thread (parameterPrefix p thread (parameterArguments p) 4) := by
  have reached:=actual_parameter_prefix p profile thread O 4 (by decide)
  have frame:=parameter_prefix_frame p thread (parameterArguments p) 4 (by decide)
  exact header_of_parameter_prefix p profile thread O _ frame.1 frame.2.1 reached

#print axioms actual_parameter_words
#print axioms actual_header
end HopperMatmul.Witness
