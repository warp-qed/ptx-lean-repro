import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

namespace PTX.Model

/-- Exact-real operations, following the paper's numerical abstraction.
The base-two exponential is explicitly exp(log(2)*x), not an opaque symbol
or an arbitrary oracle answer. -/
inductive RealUnary where
  | neg | abs | reciprocal | sqrt | reciprocalSqrt | exp2 | log2
  deriving DecidableEq, Repr

noncomputable def realUnary (operation : RealUnary) (value : ℝ) : ℝ :=
  match operation with
  | .neg => -value
  | .abs => |value|
  | .reciprocal => value⁻¹
  | .sqrt => Real.sqrt value
  | .reciprocalSqrt => (Real.sqrt value)⁻¹
  | .exp2 => Real.exp (Real.log 2 * value)
  | .log2 => Real.log value / Real.log 2

theorem real_exp2_positive (value : ℝ) : 0 < realUnary .exp2 value :=
  Real.exp_pos _

theorem real_exp2_zero : realUnary .exp2 0 = 1 := by
  simp [realUnary]

end PTX.Model
