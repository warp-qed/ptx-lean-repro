import Kernels.AmpereTiledMatmul.OutputUntaintedProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Every output matrix cell has a real active thread/register owner within
the ORIGINAL launch bounds. The construction uses the original tile coverage
Pre and the ISA C-fragment owner map. -/
theorem output_owner_exists (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (row : Fin p.m.toNat) (column : Fin p.n.toNat) :
    ∃ (thread : ThreadCoord (geometry p)) (i : Fin 4),
      tileInactive p thread p.m p.n=false ∧ outputRowIndex p thread i=row.val ∧
        outputColumnIndex p thread i=column.val := by
  have exactRows : 16*(p.m.toNat/16)=p.m.toNat:=by
    have h:=Nat.mod_eq_zero_of_dvd pre.rowsDivisible
    have division:=Nat.mod_add_div p.m.toNat 16
    omega
  have exactColumns : 8*(p.n.toNat/8)=p.n.toNat:=by
    have h:=Nat.mod_eq_zero_of_dvd pre.colsDivisible
    have division:=Nat.mod_add_div p.n.toNat 8
    omega
  have rowBound:=row.isLt
  have columnBound:=column.isLt
  have rowTileBound : row.val/16<p.m.toNat/16:=by omega
  have columnTileBound : column.val/8<p.n.toNat/8:=by omega
  have columnsPositive : 0<p.n.toNat/8:=by omega
  let tile:=row.val/16*(p.n.toNat/8)+column.val/8
  have tileBound : tile<tileCount p:=by
    change tile<(p.m.toNat/16)*(p.n.toNat/8)
    calc
      tile<row.val/16*(p.n.toNat/8)+p.n.toNat/8:=Nat.add_lt_add_left columnTileBound _
      _=(row.val/16+1)*(p.n.toNat/8):=by rw [Nat.add_mul,Nat.one_mul]
      _≤(p.m.toNat/16)*(p.n.toNat/8):=Nat.mul_le_mul_right _ rowTileBound
  have blockBound : tile/p.warps<p.grid.toNat:=by
    apply (Nat.div_lt_iff_lt_mul pre.fullWarps.1).mpr
    exact Nat.lt_of_lt_of_le tileBound pre.tileCoverage
  let localRow : Fin 16:=⟨row.val%16,Nat.mod_lt _ (by decide)⟩
  let localColumn : Fin 8:=⟨column.val%8,Nat.mod_lt _ (by decide)⟩
  let owner:=mma16816COwner localRow localColumn
  have warpBound:=Nat.mod_lt tile pre.fullWarps.1
  have laneBound:=owner.1.isLt
  have localBound : 32*(tile%p.warps)+owner.1.val<32*p.warps:=by omega
  let thread : ThreadCoord (geometry p):=
    ⟨⟨⟨tile/p.warps,blockBound⟩,⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩⟩,
     ⟨⟨32*(tile%p.warps)+owner.1.val,localBound⟩,⟨0,by change 0<1;decide⟩,⟨0,by change 0<1;decide⟩⟩⟩
  have rank : warpRank p thread=tile%p.warps:=by
    change (32*(tile%p.warps)+owner.1.val)/32=tile%p.warps
    omega
  have tileEq : tileIndex p thread=tile:=by
    change tile/p.warps*p.warps+warpRank p thread=tile
    rw [rank,Nat.mul_comm (tile/p.warps) p.warps]
    have division:=Nat.mod_add_div tile p.warps
    omega
  have lane : ((geometry p).threadId thread).lane=owner.1:=by
    apply Fin.ext
    rw [thread_id_lane]
    change (32*(tile%p.warps)+owner.1.val)%32=owner.1.val
    omega
  have position : mma16816C ((geometry p).threadId thread).lane owner.2=⟨localRow,localColumn⟩:=by
    rw [lane]
    exact mma16816C_covers localRow localColumn
  have tileRow : tile/(p.n.toNat/8)=row.val/16:=by
    dsimp only [tile]
    simpa only [Nat.mul_comm (p.n.toNat/8) (row.val/16),
      Nat.div_eq_of_lt columnTileBound,Nat.add_zero] using
      Nat.mul_add_div columnsPositive (row.val/16) (column.val/8)
  have tileColumn : tile%(p.n.toNat/8)=column.val/8:=by
    dsimp only [tile]
    simp [Nat.add_mod,Nat.mod_eq_of_lt columnTileBound]
  have active : tileInactive p thread p.m p.n=false:=by
    cases h : tileInactive p thread p.m p.n with
    | false=>rfl
    | true=>
      have wrong:=(inactive_iff_tile_out_of_range p thread pre.fullWarps.2).mp h
      rw [tileEq] at wrong
      omega
  refine ⟨thread,owner.2,active,?_,?_⟩
  · simp only [outputRowIndex,tileEq,tileRow,position]
    change 16*(row.val/16)+row.val%16=row.val
    omega
  · simp only [outputColumnIndex,tileEq,tileColumn,position]
    change 8*(column.val/8)+column.val%8=column.val
    omega

#print axioms output_owner_exists
end AmpereTiledMatmul.Verification
