import Kernels.HopperMatmulParam.OutputAddressProof
import Kernels.HopperMatmulParam.GeometryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

def outputDelta (element : Fin 4) : Nat :=
  match element.val with | 0=>0 | 1=>4 | 2=>256 | _=>260

/-- Exact equality between the source's byte offsets and all 128x4
WGMMA result coordinates, checked by Lean-kernel reduction. -/
theorem output_layout_address :
    ∀ (tid : Fin 128) (element : Fin 4),
      outputOffset (BitVec.ofNat 32 tid.val)+BitVec.ofNat 64 (outputDelta element)=
        BitVec.ofNat 64 (4*((wgmma64C 0 tid element).row.val*8+
          (wgmma64C 0 tid element).column.val)) := by decide

theorem actual_output_cell_address (p : Params) (thread : ThreadCoord (geometry p)) (element : Fin 4) :
    outputOffset (threadWord p thread)+BitVec.ofNat 64 (outputDelta element)=
      BitVec.ofNat 64 (4*((wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element).row.val*8+
        (wgmma64C 0 (wgmmaThreadLane ((geometry p).threadId thread)) element).column.val)) := by
  rw [warpgroup_lane]
  exact output_layout_address thread.localThread.x element

#print axioms output_layout_address
#print axioms actual_output_cell_address
end HopperMatmulParam
