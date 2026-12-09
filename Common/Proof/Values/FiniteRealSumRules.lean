import Common.PTX.Syntax.MmaTypes
import Mathlib.Algebra.BigOperators.Fin

namespace PTX.Model
open scoped BigOperators

/-- The recursive sum used by matrix-instruction semantics is the ordinary
finite real sum, with its original addition order retained in the definition. -/
theorem realFinSum_eq_sum (n : Nat) :
    ∀ values : Fin n → ℝ,realFinSum n values=∑ i,values i := by
  induction n with
  | zero=>intro values;simp [realFinSum]
  | succ n ih=>
    intro values
    rw [realFinSum,ih,Fin.sum_univ_castSucc]

theorem realFinSum_eq_sum_range (n : Nat) (values : Nat → ℝ) :
    realFinSum n (fun i=>values i.val)=∑ i∈Finset.range n,values i := by
  rw [realFinSum_eq_sum]
  exact Fin.sum_univ_eq_sum_range values n

#print axioms realFinSum_eq_sum
#print axioms realFinSum_eq_sum_range
end PTX.Model
