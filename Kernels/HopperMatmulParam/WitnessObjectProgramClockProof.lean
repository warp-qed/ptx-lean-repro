import Kernels.HopperMatmulParam.WitnessMBarrierCoverageProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

noncomputable def matrixWaitClock
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) : Nat :=
  (matrixObjectIteration p profile initial a b pre thread tile).clock

theorem matrix_wait_clock_strong_spaced
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (first last : Fin p.slices.toNat) (before : first < last) :
    matrixWaitClock p profile initial a b pre thread first + 19 <
      matrixWaitClock p profile initial a b pre thread last := by
  have size := (matrix_object_log_spec p profile initial a b pre thread).2.1
  have firstBound : first.val < (matrixObjectLog p profile initial a b pre thread).length := by
    rw [size]; exact first.isLt
  have lastBound : last.val < (matrixObjectLog p profile initial a b pre thread).length := by
    rw [size]; exact last.isLt
  exact (matrix_object_log_strong_spaced p profile initial a b pre thread).rel_getElem_of_lt
    firstBound lastBound before

theorem matrix_wait_clock_mono
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (first last : Fin p.slices.toNat) (before : first ≤ last) :
    matrixWaitClock p profile initial a b pre thread first ≤
      matrixWaitClock p profile initial a b pre thread last :=
  (matrix_object_clock_strictMono p profile initial a b pre thread).monotone before

theorem matrix_tile_arrival_before_wait
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) :
    matrixTileArrivalClock p profile initial a b pre tile <
      matrixWaitClock p profile initial a b pre (coord p 0) tile := by
  by_cases small : tile.val < 2
  · have lower := matrix_object_clock_lower p profile initial a b pre (coord p 0) tile
    change 25 ≤ matrixWaitClock p profile initial a b pre (coord p 0) tile at lower
    simp only [matrixTileArrivalClock,small,↓reduceDIte]
    omega
  · let source := refillSourceIndex p tile small
    have inside : source.val+2 < p.slices.toNat := by
      dsimp only [source,refillSourceIndex]
      have bound := tile.isLt
      omega
    have before : source < tile := by
      change tile.val-2 < tile.val
      omega
    have spaced := matrix_wait_clock_strong_spaced p profile initial a b pre (coord p 0) source tile before
    have clock := matrix_refill_clock_of_active p profile initial a b pre source inside
    simp only [matrixTileArrivalClock,small,↓reduceDIte]
    change matrixRefillClock p profile initial a b pre source < _
    change matrixRefillClock p profile initial a b pre source =
      matrixWaitClock p profile initial a b pre (coord p 0) source + 16 at clock
    omega

theorem matrix_wait_before_later_arrival
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (first last : Fin p.slices.toNat) (later : first.val+2 ≤ last.val) :
    matrixWaitClock p profile initial a b pre (coord p 0) first <
      matrixTileArrivalClock p profile initial a b pre last := by
  have large : ¬ last.val < 2 := by omega
  let source := refillSourceIndex p last large
  have inside : source.val+2 < p.slices.toNat := by
    dsimp only [source,refillSourceIndex]
    have bound := last.isLt
    omega
  have before : first ≤ source := by
    change first.val ≤ last.val-2
    omega
  have ordered := matrix_wait_clock_mono p profile initial a b pre (coord p 0) first source before
  have clock := matrix_refill_clock_of_active p profile initial a b pre source inside
  change matrixRefillClock p profile initial a b pre source =
    matrixWaitClock p profile initial a b pre (coord p 0) source + 16 at clock
  simp only [matrixTileArrivalClock,large,↓reduceDIte]
  change _ < matrixRefillClock p profile initial a b pre source
  omega

theorem matrix_tile_arrival_clock_lower
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) : 13 ≤ matrixTileArrivalClock p profile initial a b pre tile := by
  by_cases small : tile.val < 2
  · simp only [matrixTileArrivalClock,small,↓reduceDIte]
    omega
  · have inside : (refillSourceIndex p tile small).val+2 < p.slices.toNat := by
      change tile.val-2+2 < p.slices.toNat
      have bound := tile.isLt
      omega
    have lower := matrix_refill_clock_lower p profile initial a b pre _ inside
    simp only [matrixTileArrivalClock,small,↓reduceDIte]
    omega

#print axioms matrix_tile_arrival_before_wait
#print axioms matrix_wait_before_later_arrival
end HopperMatmulParam.Witness
