import Kernels.MoECombine.BufferAccessProof
import Kernels.MoECombine.AddressProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem byte_offset_closed (p : Params) (thread : ThreadCoord (geometry p))
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32) :
    byteOffset (rowWord p thread) (colWord p thread) p.arena.h=
      BitVec.ofNat 64 (4*(row p thread*p.arena.h.toNat+col p thread)) := by
  have hr : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread rowBound
  have hc : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread colBound
  have widened : (colWord p thread).setWidth 64=BitVec.ofNat 64 (col p thread) := by
    rw [←BitVec.ofNat_toNat,hc]
  have element : elementOffset (rowWord p thread) (colWord p thread) p.arena.h=
      BitVec.ofNat 64 (row p thread*p.arena.h.toNat+col p thread) := by
    simp only [elementOffset,rowProduct,integerWideProduct,Bool.false_eq_true,reduceIte]
    rw [hr,widened,←BitVec.ofNat_add]
  change elementOffset (rowWord p thread) (colWord p thread) p.arena.h <<< (2 : Nat)=_
  rw [element,BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 (row p thread*p.arena.h.toNat+col p thread)*BitVec.ofNat 64 4=_
  rw [←BitVec.ofNat_mul]
  congr 1
  omega

theorem matrix_cell_lt {rows cols r c : Nat} (hr : r<rows) (hc : c<cols) :
    r*cols+c<rows*cols := by
  calc
    r*cols+c<r*cols+cols:=Nat.add_lt_add_left hc _
    _=(r+1)*cols:=(Nat.succ_mul _ _).symm
    _≤rows*cols:=Nat.mul_le_mul_right cols hr

theorem active_cell_lt (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    row p thread*p.arena.h.toNat+col p thread<elements p :=
  matrix_cell_lt (active_row_lt p thread pre.rowNoWrap activeRow)
    (active_col_lt p thread pre.columnNoWrap activeCol)

theorem data_pointer_closed (p : Params) (thread : ThreadCoord (geometry p)) (buffer : Buffer)
    (rowBound : p.grid.y*p.block.y≤2^32) (colBound : p.grid.x*p.block.x≤2^32) :
    bufferPointer p buffer+byteOffset (rowWord p thread) (colWord p thread) p.arena.h=
      elementAddress p buffer (row p thread*p.arena.h.toNat+col p thread) := by
  rw [byte_offset_closed p thread rowBound colBound]
  rfl

#print axioms byte_offset_closed
#print axioms matrix_cell_lt
#print axioms active_cell_lt
#print axioms data_pointer_closed
end MoECombine
