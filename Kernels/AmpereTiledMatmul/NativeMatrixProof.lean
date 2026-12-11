import Frontend.NativeFloatBufferRules
import Kernels.AmpereTiledMatmul.SourceProof

namespace AmpereTiledMatmul.NativeMatrix
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Physical cell number in either of this kernel's two input layouts. -/
def cellIndex {rows cols : Nat} (columnMajor : Bool) (r : Fin rows) (c : Fin cols) : Fin (rows*cols) :=
  if columnMajor then
    ⟨c.val*rows+r.val,by
      calc c.val*rows+r.val < c.val*rows+rows := Nat.add_lt_add_left r.isLt _
        _ = (c.val+1)*rows := (Nat.succ_mul _ _).symm
        _ ≤ cols*rows := Nat.mul_le_mul_right rows c.isLt
        _ = rows*cols := Nat.mul_comm _ _⟩
  else
    ⟨r.val*cols+c.val,by
      calc r.val*cols+c.val < r.val*cols+cols := Nat.add_lt_add_left c.isLt _
        _ = (r.val+1)*cols := (Nat.succ_mul _ _).symm
        _ ≤ rows*cols := Nat.mul_le_mul_right cols r.isLt⟩

/-- Interpret the actual finite native values; no expected output is supplied. -/
def realMatrix (columnMajor : Bool) (rows cols : Nat) (values : Fin (rows*cols) → ℚ) : Matrix rows cols :=
  fun r c=>(values (cellIndex columnMajor r c) : ℝ)

theorem byte_from_flat_values (format : FloatFormat) (columnMajor : Bool)
    (rows cols : Nat) (values : Fin (rows*cols) → ℚ)
    (offset : Fin (format.bytes*(rows*cols))) :
    (Source.nativeFloatArrayValues format (rows*cols) values)[offset.val]?=
      some (matrixByte format columnMajor rows cols (realMatrix columnMajor rows cols values) offset) := by
  have positive:=format.bytes_positive
  let cell : Fin (rows*cols):=⟨offset.val/format.bytes,by
    apply (Nat.div_lt_iff_lt_mul positive).mpr
    simpa only [Nat.mul_comm] using offset.isLt⟩
  have rowsPositive : 0<rows := by
    by_contra h
    have hz : rows=0:=by omega
    have inside:=cell.isLt
    simp [hz] at inside
  have colsPositive : 0<cols := by
    by_contra h
    have hz : cols=0:=by omega
    have inside:=cell.isLt
    simp [hz] at inside
  let row : Fin rows:=if columnMajor then ⟨cell.val%rows,Nat.mod_lt _ rowsPositive⟩
    else ⟨cell.val/cols,(Nat.div_lt_iff_lt_mul colsPositive).mpr cell.isLt⟩
  let col : Fin cols:=if columnMajor then ⟨cell.val/rows,by
      apply (Nat.div_lt_iff_lt_mul rowsPositive).mpr
      simpa only [Nat.mul_comm] using cell.isLt⟩
    else ⟨cell.val%cols,Nat.mod_lt _ colsPositive⟩
  let j : Fin format.bytes:=⟨offset.val%format.bytes,Nat.mod_lt _ positive⟩
  have indexEq : cellIndex columnMajor row col=cell := by
    apply Fin.ext
    cases columnMajor <;> simp only [cellIndex,row,col,Bool.false_eq_true,ite_false,ite_true]
    · simpa only [Nat.mul_comm] using Nat.div_add_mod cell.val cols
    · simpa only [Nat.mul_comm] using Nat.div_add_mod cell.val rows
  have sameValue : realMatrix columnMajor rows cols values row col=(values cell : ℝ) := by
    simp only [realMatrix,indexEq]
  have sameByte : matrixByte format columnMajor rows cols
      (realMatrix columnMajor rows cols values) offset=realBytes format (values cell : ℝ) j := by
    change realBytes format (realMatrix columnMajor rows cols values row col) j=_
    rw [sameValue]
  have actual:=Source.nativeFloatArrayValues_at format (rows*cols) values cell j
  have nativeOffset : format.bytes*cell.val+j.val=offset.val:=Nat.div_add_mod offset.val format.bytes
  rw [nativeOffset] at actual
  rw [sameByte]
  exact actual

#print axioms byte_from_flat_values
end
end AmpereTiledMatmul.NativeMatrix
