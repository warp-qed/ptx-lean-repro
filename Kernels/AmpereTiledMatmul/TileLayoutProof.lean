import Kernels.AmpereTiledMatmul.DispatchProof
namespace AmpereTiledMatmul
open PTX.Model

theorem tid_word_value (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    (tidWord p thread).toNat=thread.localThread.x.val := by
  have ht : thread.localThread.x.val<32*p.warps:=thread.localThread.x.isLt
  have small : thread.localThread.x.val<2^32 := by omega
  simp [tidWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] <;> omega

theorem cta_word_value (p : Params) (thread : ThreadCoord (geometry p)) :
    (ctaWord p thread).toNat=thread.block.x.val := by
  have hb : thread.block.x.val<p.grid.toNat:=thread.block.x.isLt
  have hg:=p.grid.isLt
  have small : thread.block.x.val<2^32 := by omega
  simp [ctaWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] <;> omega

theorem block_word_value (p : Params) (hw : p.warps≤32) :
    (blockWord p).toNat=32*p.warps := by
  have small : 32*p.warps<2^32 := by omega
  simp [blockWord,BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] <;> omega

theorem warp_word_value (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    (warpWord p thread).toNat=warpRank p thread := by
  simp [warpWord,integerShift,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    tid_word_value p thread hw,warpRank]

theorem warps_word_value (p : Params) (hw : p.warps≤32) :
    (warpsWord p).toNat=p.warps := by
  simp [warpsWord,integerShift,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    block_word_value p hw]

theorem lane_word_value (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    (laneWord p thread).toNat=thread.localThread.x.val%32 := by
  simp only [laneWord,BitVec.toNat_and,tid_word_value p thread hw]
  change thread.localThread.x.val &&& (2^5-1)=thread.localThread.x.val%2^5
  exact Nat.and_two_pow_sub_one_eq_mod _ _

theorem row_tiles_word_value (m : Word) : (rowTilesWord m).toNat=m.toNat/16 := by
  simp [rowTilesWord,integerShift,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem col_tiles_word_value (n : Word) : (colTilesWord n).toNat=n.toNat/8 := by
  simp [colTilesWord,integerShift,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem tile_word_value (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    (tileWord p thread).toNat=tileIndex p thread := by
  have ht : thread.localThread.x.val<32*p.warps:=thread.localThread.x.isLt
  have hwarp : warpRank p thread<p.warps := by
    unfold warpRank
    omega
  have hb:=thread.block.x.isLt
  have hg:=p.grid.isLt
  have hsmall : thread.block.x.val*p.warps<2^64 := by
    change thread.block.x.val<p.grid.toNat at hb
    have bsmall : thread.block.x.val<2^32:=by omega
    have hmul:=Nat.mul_le_mul_left thread.block.x.val hw
    omega
  have htotal : thread.block.x.val*p.warps+warpRank p thread<2^64 := by
    have hmul:=Nat.mul_le_mul_left thread.block.x.val hw
    have bsmall : thread.block.x.val<2^32 := by
      change thread.block.x.val<p.grid.toNat at hb
      omega
    omega
  simp [tileWord,integerWideProduct,BitVec.toNat_add,BitVec.toNat_setWidth,
    cta_word_value,warps_word_value p hw,warp_word_value p thread hw,
    Nat.mod_eq_of_lt hsmall,Nat.mod_eq_of_lt htotal,tileIndex,
    Nat.mod_eq_of_lt (show warpRank p thread<2^64 by omega)] <;> omega

theorem count_word_value (m n : Word) :
    (countWord m n).toNat=(m.toNat/16)*(n.toNat/8) := by
  have hm:=m.isLt
  have hn:=n.isLt
  have hsmall : (m.toNat/16)*(n.toNat/8)<2^64 := by
    have hm' : m.toNat/16<2^32 := by omega
    have hn' : n.toNat/8<2^32 := by omega
    calc
      _ < (2^32)*(2^32) := Nat.mul_lt_mul_of_lt_of_lt hm' hn'
      _ = _ := by norm_num
  simp [countWord,integerWideProduct,row_tiles_word_value,col_tiles_word_value,
    Nat.mod_eq_of_lt hsmall] <;> omega

/-- A source-level tile guard has exactly the stated natural-number meaning
when its actual dimension words equal the launch dimensions. This lemma does
not supply that unresolved parameter-value bridge. -/
theorem inactive_iff_tile_out_of_range (p : Params) (thread : ThreadCoord (geometry p))
    (hw : p.warps≤32) :
    tileInactive p thread p.m p.n=true ↔ tileCount p≤tileIndex p thread := by
  simp [tileInactive,integerCompare,BitVec.ule,tile_word_value p thread hw,
    count_word_value,tileCount]

#print axioms tile_word_value
#print axioms count_word_value
#print axioms inactive_iff_tile_out_of_range
end AmpereTiledMatmul
