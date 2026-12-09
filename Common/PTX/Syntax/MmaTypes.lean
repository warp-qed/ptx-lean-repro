import Common.PTX.Base.Layouts.MmaFragments

namespace PTX.Model

def realFinSum : (n : Nat) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | n+1, values => realFinSum n (fun i => values i.castSucc) + values (Fin.last n)

structure Mma16816Record where
  pc : Nat
  format : FloatFormat
  a : Fin 8 → ℝ
  b : Fin 4 → ℝ
  accumulator : Fin 4 → ℝ
  result : Fin 4 → ℝ

def mma16816AValue (members : Fin 32 → Mma16816Record)
    (row column : Fin 16) : ℝ :=
  let owner := mma16816AOwner row column
  (members owner.1).a owner.2

def mma16816BValue (members : Fin 32 → Mma16816Record)
    (row : Fin 16) (column : Fin 8) : ℝ :=
  let owner := mma16816BOwner row column
  (members owner.1).b owner.2

/-- Actual input fragments are gathered through the ISA owner maps.
No uninterpreted matrix-product callback or kernel postcondition occurs here. -/
def mma16816Expected (members : Fin 32 → Mma16816Record)
    (lane : Fin 32) (element : Fin 4) : ℝ :=
  let position := mma16816C lane element
  realFinSum 16 (fun k =>
    mma16816AValue members position.row k * mma16816BValue members k position.column) +
  (members lane).accumulator element

theorem mma16816AValue_of_fragments (members : Fin 32 → Mma16816Record)
    (matrix : Fin 16 → Fin 16 → ℝ)
    (h : ∀ lane element, (members lane).a element =
      matrix (mma16816A lane element).row (mma16816A lane element).column)
    (row column : Fin 16) : mma16816AValue members row column = matrix row column := by
  unfold mma16816AValue
  rw [h, mma16816A_covers]

theorem mma16816BValue_of_fragments (members : Fin 32 → Mma16816Record)
    (matrix : Fin 16 → Fin 8 → ℝ)
    (h : ∀ lane element, (members lane).b element =
      matrix (mma16816B lane element).row (mma16816B lane element).column)
    (row : Fin 16) (column : Fin 8) :
    mma16816BValue members row column = matrix row column := by
  unfold mma16816BValue
  rw [h, mma16816B_covers]

theorem mma16816Expected_is_product (members : Fin 32 → Mma16816Record)
    (a : Fin 16 → Fin 16 → ℝ) (b c : Fin 16 → Fin 8 → ℝ)
    (ha : ∀ lane element, (members lane).a element =
      a (mma16816A lane element).row (mma16816A lane element).column)
    (hb : ∀ lane element, (members lane).b element =
      b (mma16816B lane element).row (mma16816B lane element).column)
    (hc : ∀ lane element, (members lane).accumulator element =
      c (mma16816C lane element).row (mma16816C lane element).column)
    (lane : Fin 32) (element : Fin 4) :
    mma16816Expected members lane element =
      realFinSum 16 (fun k => a (mma16816C lane element).row k *
        b k (mma16816C lane element).column) +
      c (mma16816C lane element).row (mma16816C lane element).column := by
  simp only [mma16816Expected, mma16816AValue_of_fragments members a ha,
    mma16816BValue_of_fragments members b hb, hc]

end PTX.Model
