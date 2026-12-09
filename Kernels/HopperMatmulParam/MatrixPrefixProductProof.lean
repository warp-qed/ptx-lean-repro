import Kernels.HopperMatmulParam.SourceMatrixAccumulationProof
import Common.Proof.Values.FiniteRealSumRules
namespace HopperMatmulParam
open PTX.Model
open scoped BigOperators
set_option maxHeartbeats 4000000

noncomputable def matrixIndexProduct (p : Params) (a : Matrix 64 (inner p))
    (b : Matrix (inner p) 8) (row : Fin 64) (column : Fin 8) (index : Nat) : ℝ := by
  classical
  exact if bound : index < inner p then a row ⟨index,bound⟩*b ⟨index,bound⟩ column else 0

theorem matrix_slice_eq_range
    (p : Params) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (row : Fin 64) (column : Fin 8) (slice : Nat) (bound : slice < p.slices.toNat) :
    matrixSlice p a b row column slice=
      ∑ k∈Finset.range 16,matrixIndexProduct p a b row column (16*slice+k) := by
  classical
  rw [matrixSlice,dite_eq_left bound,realFinSum_eq_sum,
    ←Fin.sum_univ_eq_sum_range (fun k=>matrixIndexProduct p a b row column (16*slice+k)) 16]
  apply Finset.sum_congr rfl
  intro k member
  have inside : 16*slice+k.val < inner p := by
    have h:=k.isLt
    change 16*slice+k.val < 16*p.slices.toNat
    omega
  simp only [matrixIndexProduct,dite_eq_left inside,tileReductionIndex]

theorem matrix_prefix_eq_range
    (p : Params) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (row : Fin 64) (column : Fin 8) (count : Nat) :
    count ≤ p.slices.toNat →
      matrixPrefix p a b row column count=
        ∑ index∈Finset.range (16*count),matrixIndexProduct p a b row column index := by
  classical
  induction count with
  | zero=>intro bound;simp [matrixPrefix]
  | succ count ih=>
    intro bound
    rw [matrixPrefix,matrix_slice_eq_range p a b row column count (by omega),ih (by omega),
      Nat.mul_succ,Finset.sum_range_add]
    exact add_comm _ _

theorem matrix_prefix_eq_product
    (p : Params) (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (row : Fin 64) (column : Fin 8) :
    matrixPrefix p a b row column p.slices.toNat=product p a b row column := by
  classical
  rw [matrix_prefix_eq_range p a b row column p.slices.toNat (Nat.le_refl _)]
  change (∑ index∈Finset.range (inner p),matrixIndexProduct p a b row column index)=
    ∑ k : Fin (inner p),a row k*b k column
  rw [←Fin.sum_univ_eq_sum_range (matrixIndexProduct p a b row column) (inner p)]
  apply Finset.sum_congr rfl
  intro k member
  simp only [matrixIndexProduct,dite_eq_left k.isLt]

#print axioms matrix_prefix_eq_product
end HopperMatmulParam
