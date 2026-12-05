import Kernels.AmpereTiledMatmul.OutputProductValueProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem thread_equal_of_tile_and_lane (p : Params) (first second : ThreadCoord (geometry p))
    (positive : 0<p.warps) (tile : tileIndex p first=tileIndex p second)
    (lane : ((geometry p).threadId first).lane=((geometry p).threadId second).lane) : first=second := by
  have firstRank:=warp_rank_lt p first
  have secondRank:=warp_rank_lt p second
  have ranks : warpRank p first=warpRank p second:=by
    have remainder:=congrArg (fun n=>n%p.warps) tile
    simpa [tileIndex,Nat.add_mod,Nat.mod_eq_of_lt firstRank,Nat.mod_eq_of_lt secondRank] using remainder
  have blockProduct : first.block.x.val*p.warps=second.block.x.val*p.warps:=by
    dsimp only [tileIndex] at tile
    omega
  have blocks : first.block.x.val=second.block.x.val:=Nat.mul_right_cancel positive blockProduct
  have firstUnit:=unit_coordinates p first
  have secondUnit:=unit_coordinates p second
  have blockEq : first.block=second.block:=by
    apply Coord3.linear_injective
    simp only [Coord3.linear,geometry,firstUnit.2.2.1,firstUnit.2.2.2,secondUnit.2.2.1,secondUnit.2.2.2,
      Nat.add_zero,Nat.mul_zero,blocks]
  have ctaEq : ((geometry p).threadId first).cta=((geometry p).threadId second).cta:=by
    simp only [LaunchGeometry.threadId,blockEq]
  have warpEq : ((geometry p).threadId first).warp=((geometry p).threadId second).warp:=
    (thread_id_warp p first).trans (ranks.trans (thread_id_warp p second).symm)
  exact (geometry p).threadId_injective (thread_id_equal_from_fields _ _ ctaEq warpEq lane)

/-- Every source output element has at most one active thread/register owner.
The proof uses original dimension bounds and the ISA C-fragment owner map. -/
theorem output_element_owner_unique (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (first second : ThreadCoord (geometry p))
    (firstActive : tileInactive p first p.m p.n=false) (secondActive : tileInactive p second p.m p.n=false)
    (i j : Fin 4) (same : outputElementIndex p first i=outputElementIndex p second j) :
    first=second ∧ i=j := by
  have firstBounds:=output_coordinates_in_bounds p initial a b pre first firstActive i
  have secondBounds:=output_coordinates_in_bounds p initial a b pre second secondActive j
  have positive : 0<p.n.toNat:=by omega
  have columns : outputColumnIndex p first i=outputColumnIndex p second j:=by
    have remainder:=congrArg (fun n=>n%p.n.toNat) same
    simpa [outputElementIndex,Nat.add_mod,Nat.mod_eq_of_lt firstBounds.2,Nat.mod_eq_of_lt secondBounds.2] using remainder
  have rowProduct : outputRowIndex p first i*p.n.toNat=outputRowIndex p second j*p.n.toNat:=by
    dsimp only [outputElementIndex] at same
    omega
  have rows : outputRowIndex p first i=outputRowIndex p second j:=Nat.mul_right_cancel positive rowProduct
  have firstRow:=(mma16816C ((geometry p).threadId first).lane i).row.isLt
  have secondRow:=(mma16816C ((geometry p).threadId second).lane j).row.isLt
  have firstColumn:=(mma16816C ((geometry p).threadId first).lane i).column.isLt
  have secondColumn:=(mma16816C ((geometry p).threadId second).lane j).column.isLt
  have tileRows : tileIndex p first/(p.n.toNat/8)=tileIndex p second/(p.n.toNat/8):=by
    dsimp only [outputRowIndex] at rows
    omega
  have tileColumns : tileIndex p first%(p.n.toNat/8)=tileIndex p second%(p.n.toNat/8):=by
    dsimp only [outputColumnIndex] at columns
    omega
  have localRow : (mma16816C ((geometry p).threadId first).lane i).row=
      (mma16816C ((geometry p).threadId second).lane j).row:=by
    apply Fin.ext
    dsimp only [outputRowIndex] at rows
    omega
  have localColumn : (mma16816C ((geometry p).threadId first).lane i).column=
      (mma16816C ((geometry p).threadId second).lane j).column:=by
    apply Fin.ext
    dsimp only [outputColumnIndex] at columns
    omega
  have owners : (((geometry p).threadId first).lane,i)=(((geometry p).threadId second).lane,j):=by
    rw [←mma16816C_owner_unique ((geometry p).threadId first).lane i,
      ←mma16816C_owner_unique ((geometry p).threadId second).lane j,localRow,localColumn]
  have tileEq : tileIndex p first=tileIndex p second:=by
    have firstDivision:=Nat.mod_add_div (tileIndex p first) (p.n.toNat/8)
    have secondDivision:=Nat.mod_add_div (tileIndex p second) (p.n.toNat/8)
    rw [tileRows,tileColumns] at firstDivision
    exact firstDivision.symm.trans secondDivision
  exact ⟨thread_equal_of_tile_and_lane p first second pre.fullWarps.1 tileEq (congrArg Prod.fst owners),
    congrArg Prod.snd owners⟩

#print axioms output_element_owner_unique
end AmpereTiledMatmul.Verification
