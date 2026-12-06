import Kernels.HopperMatmulParam.OrdinaryDataInputProof
import Kernels.HopperMatmulParam.FixedTransferInputProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- An in-bounds source byte of this real f16 tensor-map layout is inside
its matrix allocation, even for arbitrary signed TMA coordinates. -/
theorem tile_map_source_span (base : BitVec 64) (width height : Nat)
    (x y : Int) (column row raw : Nat)
    (source : (tileMap base width height).sourceByte x y column row=some raw) :
    ∃ offset,raw=base.toNat+offset ∧ offset+2≤2*(height*width):=by
  simp only [tileMap,TensorMap2D.sourceByte,Nat.cast_one,mul_one,TensorElementType.bytes] at source
  by_cases bounds : 0≤x+(column:Int) ∧ x+(column:Int)<width ∧
    0≤y+(row:Int) ∧ y+(row:Int)<height
  · rw [ite_eq_left bounds] at source
    have gxNonneg : 0≤x+(column:Int):=bounds.1
    have gxBound : (x+(column:Int)).toNat<width:=by omega
    have gyNonneg : 0≤y+(row:Int):=by simpa using bounds.2.2.1
    have gyBound : (y+(row:Int)).toNat<height:=by omega
    have multiplied:=Nat.mul_le_mul_right width (Nat.succ_le_of_lt gyBound)
    have cellBound : (y+(row:Int)).toNat*width+(x+(column:Int)).toNat<height*width:=by
      simp only [Nat.succ_mul] at multiplied
      omega
    have equal:=Option.some.inj source
    refine ⟨2*((y+(row:Int)).toNat*width+(x+(column:Int)).toNat),?_,by omega⟩
    rw [←equal]
    push_cast
    ring
  · rw [ite_eq_right bounds] at source
    cases source

def matrixInputBuffer (role : Fin 2) : Buffer:=if role.val=0 then .a else .b

theorem input_map_source_span (p : Params) (role : Fin 2) (x y : Int) (column row raw : Nat)
    (source : (inputMap p role).sourceByte x y column row=some raw) :
    ∃ offset,raw=(p.pointer (matrixInputBuffer role)).toNat+offset ∧
      offset+2≤p.byteLength (matrixInputBuffer role):=by
  fin_cases role
  · exact tile_map_source_span p.a (inner p) 64 x y column row raw source
  · simpa [matrixInputBuffer,Params.pointer,Params.byteLength,Nat.mul_comm (inner p) 8] using
      tile_map_source_span p.b (inner p) 8 x y column row raw source

#print axioms tile_map_source_span
#print axioms input_map_source_span
end HopperMatmulParam
