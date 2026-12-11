import Frontend.TensorMapArguments
import Kernels.HopperMatmulParam.TensorMapProof
namespace HopperMatmulParam.TensorMapArguments
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual unsigned API argument widths/units for this application's half,
noninterleaved2D tile,32B swizzle and zero fill. Not opaque descriptor bytes. -/
def tileArguments (base : BitVec 64) (reduction rows : Nat) : Source.TensorMapTiled2DArguments :=
  { dataType:=6,rank:=2,globalAddress:=base,
    globalDim:=fun i=>BitVec.ofNat 64 (if i.val=0 then reduction else rows),
    globalStride:=BitVec.ofNat 64 (2*reduction),
    boxDim:=fun i=>BitVec.ofNat 32 (if i.val=0 then 16 else rows),
    elementStride:=fun _=>1,interleave:=0,swizzle:=1,l2Promotion:=0,oobFill:=0 }

def aArguments (p : Params) : Source.TensorMapTiled2DArguments:=tileArguments p.a (inner p) 64
def bArguments (p : Params) : Source.TensorMapTiled2DArguments:=tileArguments p.b (inner p) 8

private theorem candidate_is_tile (base : BitVec 64) (reduction rows : Nat)
    (reductionBound : reduction≤2^31) (rowsBound : rows≤256) :
    (tileArguments base reduction rows).candidate .f16 .b32=tileMap base reduction rows := by
  have reduction64 : reduction<2^64:=by omega
  have rows64 : rows<2^64:=by omega
  have rows32 : rows<2^32:=by omega
  have stride64 : 2*reduction<2^64:=by omega
  simp [Source.TensorMapTiled2DArguments.candidate,tileArguments,tileMap,
    BitVec.toNat_ofNat] <;> omega

private theorem tile_arguments_lower (base : BitVec 64) (reduction rows : Nat)
    (reductionBound : reduction≤2^31) (rowsBound : rows≤256)
    (valid : (tileMap base reduction rows).valid) :
    (tileArguments base reduction rows).lower=.ok (tileMap base reduction rows) := by
  have header : (tileArguments base reduction rows).checkedHeader=.ok (.f16,.b32) := by rfl
  rw [Source.TensorMapTiled2DArguments.lower,header]
  simpa only [candidate_is_tile base reduction rows reductionBound rowsBound,
    if_pos valid]

/-- Original Pre is sufficient;no Oracle,output or new launch assumption. -/
theorem a_arguments_lower (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    (aArguments p).lower=.ok (aMap p) :=
  tile_arguments_lower p.a (inner p) 64 pre.coordinateRange (by decide) (a_map_valid p initial a b pre)

theorem b_arguments_lower (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    (bArguments p).lower=.ok (bMap p) :=
  tile_arguments_lower p.b (inner p) 8 pre.coordinateRange (by decide) (b_map_valid p initial a b pre)

/-- These are device ABI alias addresses. A CUDA host output object's
allocation/alignment remains a distinct host-side obligation. -/
theorem parameter_descriptor_addresses_aligned (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    p.parameterWindow.base.toNat%64=0 ∧
      (p.parameterWindow.base+128).toNat%64=0 := by
  have first:=pre.aligned .arguments
  change p.parameterWindow.base.toNat%64=0 at first
  have bound:=pre.noWrap .arguments
  change p.parameterWindow.base.toNat+p.parameterWindow.size≤2^64 at bound
  have capacity:=pre.parameterCapacity
  have noWrap : p.parameterWindow.base.toNat+128<2^64:=by omega
  refine ⟨first,?_⟩
  rw [BitVec.toNat_add]
  change (p.parameterWindow.base.toNat+128)%(2^64)%64=0
  norm_num only [Nat.reducePow] at *
  rw [Nat.mod_eq_of_lt noWrap]
  omega

#print axioms a_arguments_lower
#print axioms b_arguments_lower
#print axioms parameter_descriptor_addresses_aligned
end HopperMatmulParam.TensorMapArguments
