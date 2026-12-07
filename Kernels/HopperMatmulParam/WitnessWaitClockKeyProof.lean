import Kernels.HopperMatmulParam.WitnessObjectCtaClockProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem instruction_epoch_between
    (clocks : List Nat) (ordered : clocks.Pairwise (· < ·)) (index instruction : Nat)
    (bound : index+1 < clocks.length)
    (previous : clocks[index]'(by omega) < instruction)
    (following : instruction ≤ clocks[index+1]) :
    instructionEpoch clocks instruction false = index+1 := by
  have low := instruction_epoch_mono clocks clocks[index] instruction (by omega) true false (by simp; omega)
  have high := instruction_epoch_mono clocks instruction clocks[index+1] following false false (by simpa using following)
  have previousEpoch := instruction_epoch_at clocks ordered index (by omega) true
  have followingEpoch := instruction_epoch_at clocks ordered (index+1) bound false
  simp only [Bool.true_eq,Bool.false_eq_true,↓reduceIte,Nat.add_zero] at *
  omega

theorem matrix_wait_after_previous_cta
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    (matrixCtaClocks p profile initial a b pre thread)[tile.val]'(by
      rw [matrix_cta_clocks_length]; have bound := tile.isLt; omega) <
      matrixWaitClock p profile initial a b pre thread tile := by
  by_cases zero : tile.val = 0
  · have first : (matrixCtaClocks p profile initial a b pre thread)[tile.val]'(by
        rw [matrix_cta_clocks_length]; have bound := tile.isLt; omega) = firstBarrierSteps p thread+1 := by
      simpa only [zero] using
        (show (matrixCtaClocks p profile initial a b pre thread)[0]'(by rw [matrix_cta_clocks_length]; omega) =
          firstBarrierSteps p thread+1 from rfl)
    rw [first]
    have lower : prefillSteps p thread+7 ≤ matrixWaitClock p profile initial a b pre thread tile :=
      matrix_object_log_lower p profile initial a b pre thread _ (List.getElem_mem _)
    unfold firstBarrierSteps prefillSteps at *
    cases flag : producerFlag p thread <;> simp only [flag,Bool.false_eq_true,↓reduceIte] at * <;> omega
  · let previous : Fin p.slices.toNat := ⟨tile.val-1,by have inside := tile.isLt; omega⟩
    have previousBound : previous.val < (matrixObjectLog p profile initial a b pre thread).length := by
      rw [(matrix_object_log_spec p profile initial a b pre thread).2.1]; exact previous.isLt
    have currentBound : tile.val < (matrixObjectLog p profile initial a b pre thread).length := by
      rw [(matrix_object_log_spec p profile initial a b pre thread).2.1]; exact tile.isLt
    have before : previous.val < tile.val := by dsimp only [previous]; omega
    have spaced := (matrix_object_log_strong_spaced p profile initial a b pre thread).rel_getElem_of_lt
      previousBound currentBound before
    change matrixWaitClock p profile initial a b pre thread previous+19 <
      matrixWaitClock p profile initial a b pre thread tile at spaced
    have indexEq : previous.val+1 = tile.val := by dsimp only [previous]; omega
    have cta := matrix_wait_clock_next_cta p profile initial a b pre thread previous
    have actualCta : (matrixCtaClocks p profile initial a b pre thread)[tile.val]'(by
        rw [matrix_cta_clocks_length]; have inside := tile.isLt; omega) =
        matrixWaitClock p profile initial a b pre thread previous+10 := by
      simpa only [indexEq] using cta
    rw [actualCta]
    omega

theorem matrix_wait_clock_epoch
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    instructionEpoch (matrixCtaClocks p profile initial a b pre thread)
      (matrixWaitClock p profile initial a b pre thread tile) false = tile.val+1 := by
  apply instruction_epoch_between _ (matrix_cta_clocks_ordered p profile initial a b pre thread)
    tile.val _ (by rw [matrix_cta_clocks_length]; have inside := tile.isLt; omega)
    (matrix_wait_after_previous_cta p profile initial a b pre thread tile)
  rw [matrix_wait_clock_next_cta]
  omega

/-- All 128 actual selected waits for tile q have the SAME proof key.
Producer/nonproducer dynamic clocks need not be equal. -/
theorem matrix_source_wait_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    matrixSourceClockKey p profile initial a b pre thread
      (matrixWaitClock p profile initial a b pre thread tile) 0 false = (tile.val+1,-10,0,0) := by
  unfold matrixSourceClockKey
  simp only [Bool.not_false,Bool.true_and,Nat.lt_irrefl,decide_false,Bool.false_eq_true,↓reduceIte]
  rw [matrix_wait_clock_epoch]
  have bound : tile.val+1 < (matrixCtaClocks p profile initial a b pre thread).length := by
    rw [matrix_cta_clocks_length]; have inside := tile.isLt; omega
  rw [List.getElem?_eq_getElem bound]
  simp only [Option.getD_some]
  rw [matrix_wait_clock_next_cta]
  have offset : (matrixWaitClock p profile initial a b pre thread tile : Int) -
      ((matrixWaitClock p profile initial a b pre thread tile+10 : Nat) : Int) = -10 := by omega
  rw [offset]

theorem matrix_wait_id_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    matrixGraphClockKey p profile initial a b pre w (matrixWaitId p profile initial a b pre thread tile) =
      (tile.val+1,-10,0,0) := by
  have here := matrix_wait_id_here p profile initial a b pre w thread tile
  rw [matrix_graph_clock_key_program p profile initial a b pre w _ _ _ here rfl]
  simpa only [matrixOriginClockKey,matrixWaitEvent,matrixWaitClock,matrix_owner_coord] using
    matrix_source_wait_key p profile initial a b pre thread tile

#print axioms matrix_wait_after_previous_cta
#print axioms matrix_wait_clock_epoch
#print axioms matrix_source_wait_key
#print axioms matrix_wait_id_clock_key
end HopperMatmulParam.Witness
