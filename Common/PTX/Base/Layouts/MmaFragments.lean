import Common.PTX.Base.Packing

namespace PTX.Model

structure MatrixPosition (rows columns : Nat) where
  row : Fin rows
  column : Fin columns
  deriving DecidableEq, Repr

/-- PTX 9.4 §9.7.16.5.8, f16/bf16 m16n8k16 fragments. Indices enumerate
scalar elements low-to-high in the packed register tuple. -/
def mma16816A (lane : Fin 32) (element : Fin 8) : MatrixPosition 16 16 :=
  { row := ⟨lane.val / 4 + 8 * ((element.val / 2) % 2), by omega⟩
    column := ⟨2 * (lane.val % 4) + element.val % 2 + 8 * (element.val / 4), by omega⟩ }

def mma16816B (lane : Fin 32) (element : Fin 4) : MatrixPosition 16 8 :=
  { row := ⟨2 * (lane.val % 4) + element.val % 2 + 8 * (element.val / 2), by omega⟩
    column := ⟨lane.val / 4, by omega⟩ }

def mma16816C (lane : Fin 32) (element : Fin 4) : MatrixPosition 16 8 :=
  { row := ⟨lane.val / 4 + 8 * (element.val / 2), by omega⟩
    column := ⟨2 * (lane.val % 4) + element.val % 2, by omega⟩ }

def mma16816AOwner (row column : Fin 16) : Fin 32 × Fin 8 :=
  (⟨4 * (row.val % 8) + (column.val % 8) / 2, by omega⟩,
   ⟨2 * (row.val / 8) + column.val % 2 + 4 * (column.val / 8), by omega⟩)

def mma16816BOwner (row : Fin 16) (column : Fin 8) : Fin 32 × Fin 4 :=
  (⟨4 * column.val + (row.val % 8) / 2, by omega⟩,
   ⟨row.val % 2 + 2 * (row.val / 8), by omega⟩)

def mma16816COwner (row : Fin 16) (column : Fin 8) : Fin 32 × Fin 4 :=
  (⟨4 * (row.val % 8) + column.val / 2, by omega⟩,
   ⟨2 * (row.val / 8) + column.val % 2, by omega⟩)

theorem mma16816A_covers :
    ∀ row column : Fin 16,
      mma16816A (mma16816AOwner row column).1 (mma16816AOwner row column).2 =
        ⟨row, column⟩ := by decide

theorem mma16816B_covers :
    ∀ (row : Fin 16) (column : Fin 8),
      mma16816B (mma16816BOwner row column).1 (mma16816BOwner row column).2 =
        ⟨row, column⟩ := by decide

theorem mma16816C_covers :
    ∀ (row : Fin 16) (column : Fin 8),
      mma16816C (mma16816COwner row column).1 (mma16816COwner row column).2 =
        ⟨row, column⟩ := by decide

theorem mma16816A_owner_unique :
    ∀ (lane : Fin 32) (element : Fin 8),
      mma16816AOwner (mma16816A lane element).row (mma16816A lane element).column =
        (lane, element) := by decide

theorem mma16816B_owner_unique :
    ∀ (lane : Fin 32) (element : Fin 4),
      mma16816BOwner (mma16816B lane element).row (mma16816B lane element).column =
        (lane, element) := by decide

theorem mma16816C_owner_unique :
    ∀ (lane : Fin 32) (element : Fin 4),
      mma16816COwner (mma16816C lane element).row (mma16816C lane element).column =
        (lane, element) := by decide

end PTX.Model
