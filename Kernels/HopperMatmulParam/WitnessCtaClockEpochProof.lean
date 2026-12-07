import Kernels.HopperMatmulParam.WitnessCausalityClockKey
import Kernels.HopperMatmulParam.WitnessCtaInventoryClockAlignmentProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem sorted_clocks_prefix_count_at
    (clocks : List Nat) (ordered : clocks.Pairwise (· < ·))
    (index : Nat) (bound : index < clocks.length) (delta : Nat) (deltaBound : delta ≤ 1) :
    (clocks.filter (fun clock => decide (clock < clocks[index]+delta))).length = index+delta := by
  induction clocks generalizing index with
  | nil => simp at bound
  | cons head tail ih =>
    cases index with
    | zero =>
      have empty : tail.filter (fun clock => decide (clock < head+delta)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro clock member passes
        have selected : clock < head+delta := of_decide_eq_true passes
        have larger := (List.pairwise_cons.mp ordered).1 clock member
        omega
      simp only [List.getElem_cons_zero,List.filter_cons]
      split_ifs with passes
      · rw [empty]
        simp only [List.length_cons,List.length_nil]
        simp only [decide_eq_true_eq] at passes
        omega
      · rw [empty]
        simp only [List.length_nil]
        simp only [decide_eq_true_eq] at passes
        omega
    | succ index =>
      have tailBound : index < tail.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using bound
      have smaller := (List.pairwise_cons.mp ordered).1 tail[index] (List.getElem_mem tailBound)
      have passes : head < tail[index]+delta := by omega
      have counted := ih (List.pairwise_cons.mp ordered).2 index tailBound
      simp only [List.getElem_cons_succ,List.filter_cons,passes,decide_true,↓reduceIte,List.length_cons]
      omega

theorem instruction_epoch_at
    (clocks : List Nat) (ordered : clocks.Pairwise (· < ·)) (index : Nat)
    (bound : index < clocks.length) (afterArrival : Bool) :
    instructionEpoch clocks clocks[index] afterArrival = index+(if afterArrival then 1 else 0) := by
  exact sorted_clocks_prefix_count_at clocks ordered index bound _
    (by cases afterArrival <;> simp)

theorem matrix_cta_clock_epoch_at
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p))
    (i : Fin (1+p.slices.toNat)) (afterArrival : Bool) :
    instructionEpoch (matrixCtaClocks p profile initial a b pre thread)
      ((matrixCtaInventory p profile initial a b pre w).point thread i).instruction afterArrival =
      i.val+(if afterArrival then 1 else 0) := by
  rw [matrix_cta_inventory_clock_at]
  exact instruction_epoch_at _ (matrix_cta_clocks_ordered p profile initial a b pre thread) i.val _ afterArrival

#print axioms sorted_clocks_prefix_count_at
#print axioms instruction_epoch_at
#print axioms matrix_cta_clock_epoch_at
end HopperMatmulParam.Witness
