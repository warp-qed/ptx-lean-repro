import Common.PTX.Base.Packing
import Common.PTX.Base.Address

namespace PTX.Model

inductive LdMatrixCount where
  | one | two | four
  deriving DecidableEq, Repr

def LdMatrixCount.registers : LdMatrixCount → Nat
  | .one => 1 | .two => 2 | .four => 4

theorem LdMatrixCount.bounds (count : LdMatrixCount) :
    0 < count.registers ∧ count.registers ≤ 4 := by
  cases count <;> decide

structure LdMatrixSelection where
  addressLane : Fin 32
  column : Fin 8
  deriving DecidableEq, Repr

/-- PTX 9.4 §9.7.16.5.15 m8n8.b16: four consecutive lanes receive one row.
Transpose exchanges the source row/column before choosing its address lane. -/
def ldMatrixSelection (count : LdMatrixCount) (transpose : Bool)
    (lane : Fin 32) (matrix : Fin count.registers) (half : Fin 2) : LdMatrixSelection :=
  let row := if transpose then 2 * (lane.val % 4) + half.val else lane.val / 4
  let column := if transpose then lane.val / 4 else 2 * (lane.val % 4) + half.val
  have hb := count.bounds
  { addressLane := ⟨8 * matrix.val + row, by
      dsimp [row]
      split <;> omega⟩
    column := ⟨column, by
      dsimp [column]
      split <;> omega⟩ }

structure LdMatrixRecord where
  pc : Nat
  count : LdMatrixCount
  transpose : Bool
  format : FloatFormat
  /-- Only row-supplying lanes consume this address on sm_80+.
  An unused generic operand can fail to resolve without making the load fail. -/
  address : Option ByteAddress
  source : Fin (2 * count.registers) → ByteAddress
  values : Fin count.registers → Fin 2 → ℝ

theorem ldMatrix_nontrans_selection (count : LdMatrixCount)
    (lane : Fin 32) (matrix : Fin count.registers) (half : Fin 2) :
    (ldMatrixSelection count false lane matrix half).addressLane.val =
        8 * matrix.val + lane.val / 4 ∧
    (ldMatrixSelection count false lane matrix half).column.val =
        2 * (lane.val % 4) + half.val := by
  exact ⟨rfl, rfl⟩

theorem ldMatrix_trans_selection (count : LdMatrixCount)
    (lane : Fin 32) (matrix : Fin count.registers) (half : Fin 2) :
    (ldMatrixSelection count true lane matrix half).addressLane.val =
        8 * matrix.val + 2 * (lane.val % 4) + half.val ∧
    (ldMatrixSelection count true lane matrix half).column.val = lane.val / 4 := by
  constructor
  · simp [ldMatrixSelection, Nat.add_assoc]
  · rfl

end PTX.Model
