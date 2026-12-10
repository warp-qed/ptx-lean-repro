import Frontend.NativeFloatBufferRules
import Kernels.ScalarMatmul.SourceProof

namespace ScalarMatmul.NativeMatrix
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

def cellIndex {rows cols : Nat} (r : Fin rows) (c : Fin cols) : Fin (rows*cols) :=
  ⟨r.val*cols+c.val,by
    calc r.val*cols+c.val < r.val*cols+cols := Nat.add_lt_add_left c.isLt _
      _ = (r.val+1)*cols := (Nat.succ_mul _ _).symm
      _ ≤ rows*cols := Nat.mul_le_mul_right cols r.isLt⟩

/-- Row-major interpretation of actual decoded finite native values.
Zero rows/columns require no element and remain admitted by this adapter. -/
def realMatrix (rows cols : Nat) (values : Fin (rows*cols) → ℚ) : Matrix rows cols :=
  fun r c=>(values (cellIndex r c) : ℝ)

theorem byte_from_flat_values (rows cols : Nat) (values : Fin (rows*cols) → ℚ)
    (offset : Fin (4*(rows*cols))) :
    (Source.nativeFloatArrayValues .f32 (rows*cols) values)[offset.val]?=
      some (matrixByte rows cols (realMatrix rows cols values) offset) := by
  let cell : Fin (rows*cols):=⟨offset.val/4,by have :=offset.isLt;omega⟩
  have colsPositive : 0<cols := by
    have inside:=cell.isLt
    by_contra nonpositive
    have zero : cols=0 := by omega
    simp [zero] at inside
  let r : Fin rows:=⟨cell.val/cols,(Nat.div_lt_iff_lt_mul colsPositive).mpr cell.isLt⟩
  let c : Fin cols:=⟨cell.val%cols,Nat.mod_lt _ colsPositive⟩
  let j : Fin 4:=⟨offset.val%4,by omega⟩
  have indexEq : (cellIndex r c).val=cell.val := by
    dsimp only [cellIndex,r,c]
    simpa only [Nat.mul_comm] using Nat.div_add_mod cell.val cols
  have cellEq : cellIndex r c=cell:=Fin.ext indexEq
  have byteEq : 4*(r.val*cols+c.val)+j.val=offset.val := by
    change 4*(cellIndex r c).val+j.val=offset.val
    rw [indexEq]
    exact Nat.div_add_mod offset.val 4
  have bound : 4*(r.val*cols+c.val)+j.val<4*(rows*cols) := by rw [byteEq];exact offset.isLt
  have spec:=matrix_byte_at_cell rows cols (realMatrix rows cols values) r c j bound
  have sameOffset : (⟨4*(r.val*cols+c.val)+j.val,bound⟩ : Fin (4*(rows*cols)))=offset :=
    Fin.ext byteEq
  rw [sameOffset] at spec
  have actual:=Source.nativeFloatArrayValues_at .f32 (rows*cols) values cell j
  have nativeOffset : 4*cell.val+j.val=offset.val := Nat.div_add_mod offset.val 4
  change (Source.nativeFloatArrayValues .f32 (rows*cols) values)[4*cell.val+j.val]?=
    some (realBytes .f32 (values cell : ℝ) j) at actual
  rw [nativeOffset] at actual
  rw [spec]
  simpa only [realMatrix,cellEq] using actual

#print axioms byte_from_flat_values
end
end ScalarMatmul.NativeMatrix
