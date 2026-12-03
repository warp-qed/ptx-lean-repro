import Kernels.AmpereTiledMatmul.GeometryProof
namespace AmpereTiledMatmul
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- aRowOffset/bRowOffset are HALF-ELEMENT offsets in Proof.lean; source
shared pointers are BYTES, so the factor2 is essential. Only the first16
lanes supply x2 rows on sm80+, as in the actual backend. -/
theorem lane_shared_offsets (lane : Fin 32) :
    (integerShift true false (BitVec.ofNat 32 lane.val) 4).toNat=16*lane.val ∧
    (integerShift true false (BitVec.ofNat 32 lane.val) 3).toNat=8*lane.val ∧
    (aLdmatrixOffset (BitVec.ofNat 32 lane.val)).toNat=2*aRowOffset lane ∧
    2*aRowOffset lane+16≤512 ∧
    (lane.val<16 →
      (bLdmatrixOffset (BitVec.ofNat 32 lane.val)).toNat=512+2*bRowOffset lane ∧
      2*bRowOffset lane+16≤256) := by
  fin_cases lane <;> decide

theorem warp_shared_base_value (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) : (warpSharedBase p thread).toNat=warpRank p thread*768 := by
  have warpBound:=warp_rank_lt p thread
  have small : warpRank p thread*768<2^32 := by omega
  unfold warpSharedBase
  rw [BitVec.toNat_mul,warp_word_value p thread hw]
  change (warpRank p thread*768)%2^32=warpRank p thread*768
  exact Nat.mod_eq_of_lt small

theorem shared_a_copy_value (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    (sharedACopy p thread).toNat=
      warpRank p thread*768+16*((geometry p).threadId thread).lane.val := by
  let lane:=((geometry p).threadId thread).lane
  have offsets:=lane_shared_offsets lane
  have offset : (integerShift true false (laneWord p thread) 4).toNat=16*lane.val := by
    rw [thread_lane_word p thread hw]
    exact offsets.1
  have warpBound:=warp_rank_lt p thread
  have laneBound:=lane.isLt
  have small : warpRank p thread*768+16*lane.val<2^32 := by omega
  unfold sharedACopy
  rw [BitVec.toNat_add,warp_shared_base_value p thread hw,offset]
  exact Nat.mod_eq_of_lt small

theorem shared_b_copy_value (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    (sharedBCopy p thread).toNat=
      warpRank p thread*768+512+8*((geometry p).threadId thread).lane.val := by
  let lane:=((geometry p).threadId thread).lane
  have offsets:=lane_shared_offsets lane
  have offset : (integerShift true false (laneWord p thread) 3).toNat=8*lane.val := by
    rw [thread_lane_word p thread hw]
    exact offsets.2.1
  have laneBound:=lane.isLt
  have inner : (integerShift true false (laneWord p thread) 3+512).toNat=8*lane.val+512 := by
    rw [BitVec.toNat_add,offset]
    change (8*lane.val+512)%2^32=8*lane.val+512
    exact Nat.mod_eq_of_lt (by omega)
  have warpBound:=warp_rank_lt p thread
  have small : warpRank p thread*768+(8*lane.val+512)<2^32 := by omega
  unfold sharedBCopy
  rw [BitVec.toNat_add,warp_shared_base_value p thread hw,inner]
  calc
    _ = warpRank p thread*768+(8*lane.val+512) := Nat.mod_eq_of_lt small
    _ = _ := by dsimp only [lane];omega

theorem shared_a_row_value (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    (sharedARow p thread).toNat=
      warpRank p thread*768+2*aRowOffset ((geometry p).threadId thread).lane := by
  let lane:=((geometry p).threadId thread).lane
  have offsets:=lane_shared_offsets lane
  have offset : (aLdmatrixOffset (laneWord p thread)).toNat=2*aRowOffset lane := by
    rw [thread_lane_word p thread hw]
    exact offsets.2.2.1
  have rowBound:=offsets.2.2.2.1
  have warpBound:=warp_rank_lt p thread
  have small : warpRank p thread*768+2*aRowOffset lane<2^32 := by omega
  unfold sharedARow
  rw [BitVec.toNat_add,warp_shared_base_value p thread hw,offset]
  exact Nat.mod_eq_of_lt small

theorem shared_b_supplied_row_value (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) (provided : ((geometry p).threadId thread).lane.val<16) :
    (sharedBRow p thread).toNat=
      warpRank p thread*768+512+2*bRowOffset ((geometry p).threadId thread).lane := by
  let lane:=((geometry p).threadId thread).lane
  have offsets:=(lane_shared_offsets lane).2.2.2.2 provided
  have offset : (bLdmatrixOffset (laneWord p thread)).toNat=512+2*bRowOffset lane := by
    rw [thread_lane_word p thread hw]
    exact offsets.1
  have rowBound:=offsets.2
  have warpBound:=warp_rank_lt p thread
  have small : warpRank p thread*768+(512+2*bRowOffset lane)<2^32 := by omega
  unfold sharedBRow
  rw [BitVec.toNat_add,warp_shared_base_value p thread hw,offset]
  calc
    _ = warpRank p thread*768+(512+2*bRowOffset lane) := Nat.mod_eq_of_lt small
    _ = _ := by dsimp only [lane];omega

#print axioms lane_shared_offsets
#print axioms shared_a_copy_value
#print axioms shared_b_copy_value
#print axioms shared_a_row_value
#print axioms shared_b_supplied_row_value
end AmpereTiledMatmul
