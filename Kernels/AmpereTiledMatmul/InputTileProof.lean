import Kernels.AmpereTiledMatmul.InputElementByteProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem active_input_tile_row_bound (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (row : Fin 16) :
    16*(tileIndex p thread/(p.n.toNat/8))+row.val<p.m.toNat := by
  obtain ⟨_,rowTile,_⟩:=active_tile_coordinate_bounds p thread pre.fullWarps.2 active
  have exactRows : 16*(p.m.toNat/16)=p.m.toNat:=by
    have remainder:=Nat.mod_eq_zero_of_dvd pre.rowsDivisible
    have division:=Nat.mod_add_div p.m.toNat 16
    omega
  have rowBound:=row.isLt
  omega

theorem active_input_tile_column_bound (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (column : Fin 8) :
    8*(tileIndex p thread%(p.n.toNat/8))+column.val<p.n.toNat := by
  obtain ⟨_,_,columnTile⟩:=active_tile_coordinate_bounds p thread pre.fullWarps.2 active
  have exactColumns : 8*(p.n.toNat/8)=p.n.toNat:=by
    have remainder:=Nat.mod_eq_zero_of_dvd pre.colsDivisible
    have division:=Nat.mod_add_div p.n.toNat 8
    omega
  have columnBound:=column.isLt
  omega

theorem input_slice_coordinate_bound (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (slice : Nat) (before : slice<p.k.toNat/16) (k : Fin 16) :
    16*slice+k.val<p.k.toNat := by
  have exactInner : 16*(p.k.toNat/16)=p.k.toNat:=by
    have remainder:=Nat.mod_eq_zero_of_dvd pre.innerDivisible
    have division:=Nat.mod_add_div p.k.toNat 16
    omega
  have coordinateBound:=k.isLt
  omega

/-- Mathematical source tiles of the original specification. The bounds are
proved from the unchanged original Pre and source dispatch; these definitions
do not supply values to the interpreter or its execution witness. -/
def aInputTile (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat) (before : slice<p.k.toNat/16) :
    Matrix 16 16 :=
  fun row k=>a
    ⟨16*(tileIndex p thread/(p.n.toNat/8))+row.val,active_input_tile_row_bound p initial a b pre thread active row⟩
    ⟨16*slice+k.val,input_slice_coordinate_bound p initial a b pre slice before k⟩

def bInputTile (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (thread : ThreadCoord (geometry p))
    (active : tileInactive p thread p.m p.n=false) (slice : Nat) (before : slice<p.k.toNat/16) :
    Matrix 16 8 :=
  fun k column=>b
    ⟨16*slice+k.val,input_slice_coordinate_bound p initial a b pre slice before k⟩
    ⟨8*(tileIndex p thread%(p.n.toNat/8))+column.val,active_input_tile_column_bound p initial a b pre thread active column⟩

#print axioms active_input_tile_row_bound
#print axioms active_input_tile_column_bound
#print axioms input_slice_coordinate_bound
end AmpereTiledMatmul.Verification
