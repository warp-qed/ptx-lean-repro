import Common.PTX.Base.Layouts.WgmmaFragments

namespace PTX.Model

theorem WgmmaN.columns_positive (n : WgmmaN) : 0 < n.columns := by
  unfold WgmmaN.columns
  omega

/-- A logical partition of collective shared B reads, not an assertion that
hardware stores B fragments in these registers. Across 128 participants each
owns N/8 reads; all 16*N source elements occur exactly once. Since these weak
async events have no issuer po, this partition assigns event identities only. -/
def wgmma64B (n : WgmmaN) (thread : Fin 128) (piece : Fin (n.val + 1)) :
    MatrixPosition 16 n.columns :=
  let linear := 128 * piece.val + thread.val
  { row := ⟨linear / n.columns, by
      apply (Nat.div_lt_iff_lt_mul n.columns_positive).2
      have hp := piece.isLt
      have ht := thread.isLt
      unfold WgmmaN.columns
      dsimp [linear]
      omega⟩
    column := ⟨linear % n.columns, Nat.mod_lt _ n.columns_positive⟩ }

def wgmma64BOwner (n : WgmmaN) (row : Fin 16) (column : Fin n.columns) :
    Fin 128 × Fin (n.val + 1) :=
  let linear := row.val * n.columns + column.val
  (⟨linear % 128, Nat.mod_lt _ (by decide)⟩,
   ⟨linear / 128, by
     apply (Nat.div_lt_iff_lt_mul (by decide)).2
     have hrow : row.val + 1 ≤ 16 := by omega
     have hlinear : linear < 16 * n.columns := by
       calc
         row.val * n.columns + column.val < row.val * n.columns + n.columns :=
           Nat.add_lt_add_left column.isLt _
         _ = (row.val + 1) * n.columns := by rw [Nat.add_mul, Nat.one_mul]
         _ ≤ 16 * n.columns := Nat.mul_le_mul_right _ hrow
     unfold WgmmaN.columns at hlinear
     omega⟩)

theorem wgmma64B_covers (n : WgmmaN) (row : Fin 16) (column : Fin n.columns) :
    wgmma64B n (wgmma64BOwner n row column).1 (wgmma64BOwner n row column).2 =
      ⟨row, column⟩ := by
  apply congrArg₂ MatrixPosition.mk
  · apply Fin.ext
    simp only [wgmma64BOwner]
    rw [Nat.div_add_mod, Nat.mul_comm row.val n.columns,
      Nat.mul_add_div n.columns_positive, Nat.div_eq_of_lt column.isLt, Nat.add_zero]
  · apply Fin.ext
    simp only [wgmma64BOwner]
    rw [Nat.div_add_mod, Nat.mul_add_mod_of_lt column.isLt]

theorem wgmma64B_owner_unique (n : WgmmaN) (thread : Fin 128)
    (piece : Fin (n.val + 1)) :
    wgmma64BOwner n (wgmma64B n thread piece).row (wgmma64B n thread piece).column =
      (thread, piece) := by
  apply Prod.ext
  · apply Fin.ext
    simp only [wgmma64B, wgmma64BOwner]
    rw [Nat.div_add_mod', Nat.mul_add_mod, Nat.mod_eq_of_lt thread.isLt]
  · apply Fin.ext
    simp only [wgmma64B, wgmma64BOwner]
    rw [Nat.div_add_mod', Nat.mul_add_div (by decide),
      Nat.div_eq_of_lt thread.isLt, Nat.add_zero]

end PTX.Model
