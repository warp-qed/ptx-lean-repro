import Common.PTX.Syntax.WgmmaTypes
import Common.PTX.Base.Layouts.WgmmaOperandMap
import Common.PTX.Syntax.MmaTypes

namespace PTX.Model

def wgmma64AValue {n : WgmmaN} (members : Fin 128 → WgmmaIssueRecord n)
    (row : Fin 64) (k : Fin 16) : ℝ :=
  let owner := wgmma64AOwner row k
  (members owner.1).a owner.2

def wgmma64BValue {n : WgmmaN} (members : Fin 128 → WgmmaIssueRecord n)
    (k : Fin 16) (column : Fin n.columns) : ℝ :=
  let owner := wgmma64BOwner n k column
  (members owner.1).b owner.2

def wgmmaSign (negate : Bool) (value : ℝ) : ℝ := if negate then -value else value

/-- Matrix arithmetic on recorded actual input values. This function is not an
unconditional constraint on Oracle D; global synchronization must justify the
result rule. It contains no kernel-specific shape, output or Post callback. -/
def wgmma64Expected {n : WgmmaN} (members : Fin 128 → WgmmaIssueRecord n)
    (thread : Fin 128) (element : Fin n.accumulators) : ℝ :=
  let position := wgmma64C n thread element
  let record := members thread
  realFinSum 16 (fun k =>
    wgmmaSign record.negateA (wgmma64AValue members position.row k) *
    wgmmaSign record.negateB (wgmma64BValue members k position.column)) +
  (if record.accumulate then record.accumulator element else 0)

theorem wgmma64AValue_of_fragments {n : WgmmaN} (members : Fin 128 → WgmmaIssueRecord n)
    (matrix : Fin 64 → Fin 16 → ℝ)
    (h : ∀ thread element, (members thread).a element =
      matrix (wgmma64A thread element).row (wgmma64A thread element).column)
    (row : Fin 64) (k : Fin 16) :
    wgmma64AValue members row k = matrix row k := by
  unfold wgmma64AValue
  rw [h, wgmma64A_covers]

theorem wgmma64BValue_of_fragments {n : WgmmaN} (members : Fin 128 → WgmmaIssueRecord n)
    (matrix : Fin 16 → Fin n.columns → ℝ)
    (h : ∀ thread piece, (members thread).b piece =
      matrix (wgmma64B n thread piece).row (wgmma64B n thread piece).column)
    (k : Fin 16) (column : Fin n.columns) :
    wgmma64BValue members k column = matrix k column := by
  unfold wgmma64BValue
  rw [h, wgmma64B_covers]

theorem wgmma64Expected_is_product {n : WgmmaN}
    (members : Fin 128 → WgmmaIssueRecord n)
    (a : Fin 64 → Fin 16 → ℝ) (b : Fin 16 → Fin n.columns → ℝ)
    (c : Fin 64 → Fin n.columns → ℝ)
    (ha : ∀ thread element, (members thread).a element =
      a (wgmma64A thread element).row (wgmma64A thread element).column)
    (hb : ∀ thread piece, (members thread).b piece =
      b (wgmma64B n thread piece).row (wgmma64B n thread piece).column)
    (hc : ∀ thread element, (members thread).accumulator element =
      c (wgmma64C n thread element).row (wgmma64C n thread element).column)
    (thread : Fin 128) (element : Fin n.accumulators) :
    wgmma64Expected members thread element =
      realFinSum 16 (fun k =>
        wgmmaSign (members thread).negateA (a (wgmma64C n thread element).row k) *
        wgmmaSign (members thread).negateB (b k (wgmma64C n thread element).column)) +
      (if (members thread).accumulate then
        c (wgmma64C n thread element).row (wgmma64C n thread element).column else 0) := by
  simp only [wgmma64Expected, wgmma64AValue_of_fragments members a ha,
    wgmma64BValue_of_fragments members b hb, hc]

end PTX.Model
