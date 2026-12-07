import Kernels.HopperMatmulParam.WitnessObjectClockProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

noncomputable def matrixTileArrivalClock
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) : Nat :=
  if first : tile.val < 2 then 13+3*tile.val
  else matrixRefillClock p profile initial a b pre (refillSourceIndex p tile first)

noncomputable def matrixTileCopyClock
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (role : Fin 2) : Nat :=
  matrixTileArrivalClock p profile initial a b pre tile + 1 + role.val

theorem matrix_tile_arrival_origin
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) :
    (matrixTileArrivalEvent p profile initial a b pre tile).origin =
      .program ⟨(geometry p).threadId (coord p 0),matrixTileArrivalClock p profile initial a b pre tile,0,0⟩ := by
  unfold matrixTileArrivalEvent matrixTileArrivalClock
  split_ifs <;> rfl

theorem matrix_tile_copy_origin
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (tile : Fin p.slices.toNat) (role : Fin 2) :
    (matrixTileCopyEvent p profile initial a b pre tile role).origin =
      .asynchronous ((geometry p).threadId (coord p 0))
        (matrixTileCopyClock p profile initial a b pre tile role) 0 (2*(inputMap p role).elements+1) := by
  unfold matrixTileCopyEvent matrixTileCopyClock matrixTileArrivalClock
  split_ifs with first
  · simp [matrixPrefillCopyEvent,copyObjectEvent,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    omega
  · rfl

theorem matrix_refill_clocks_spaced
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (first last : Fin p.slices.toNat)
    (firstInside : first.val+2 < p.slices.toNat) (lastInside : last.val+2 < p.slices.toNat)
    (before : first < last) :
    matrixRefillClock p profile initial a b pre first + 3 <
      matrixRefillClock p profile initial a b pre last := by
  rw [matrix_refill_clock_of_active p profile initial a b pre first firstInside,
    matrix_refill_clock_of_active p profile initial a b pre last lastInside]
  have spaced := matrix_object_clock_spaced p profile initial a b pre (coord p 0) first last before
  omega

theorem matrix_tile_arrival_clock_strictMono
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StrictMono (matrixTileArrivalClock p profile initial a b pre) := by
  intro first last before
  have beforeNat : first.val < last.val := before
  by_cases firstSmall : first.val < 2
  · by_cases lastSmall : last.val < 2
    · simp only [matrixTileArrivalClock,firstSmall,lastSmall,↓reduceDIte]
      omega
    · simp only [matrixTileArrivalClock,firstSmall,lastSmall,↓reduceDIte]
      have inside : (refillSourceIndex p last lastSmall).val+2 < p.slices.toNat := by
        change last.val-2+2 < p.slices.toNat
        have bound := last.isLt
        omega
      have lower := matrix_refill_clock_lower p profile initial a b pre
        (refillSourceIndex p last lastSmall) inside
      omega
  · by_cases lastSmall : last.val < 2
    · omega
    · simp only [matrixTileArrivalClock,firstSmall,lastSmall,↓reduceDIte]
      have firstInside : (refillSourceIndex p first firstSmall).val+2 < p.slices.toNat := by
        change first.val-2+2 < p.slices.toNat
        have bound := first.isLt
        omega
      have lastInside : (refillSourceIndex p last lastSmall).val+2 < p.slices.toNat := by
        change last.val-2+2 < p.slices.toNat
        have bound := last.isLt
        omega
      have sourceBefore : refillSourceIndex p first firstSmall < refillSourceIndex p last lastSmall := by
        change first.val-2 < last.val-2
        omega
      have spaced := matrix_refill_clocks_spaced p profile initial a b pre _ _
        firstInside lastInside sourceBefore
      omega

theorem matrix_tile_copy_clock_strictMono
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (role : Fin 2) :
    StrictMono (fun tile => matrixTileCopyClock p profile initial a b pre tile role) := by
  intro first last before
  change matrixTileArrivalClock p profile initial a b pre first + 1 + role.val <
    matrixTileArrivalClock p profile initial a b pre last + 1 + role.val
  have clock := matrix_tile_arrival_clock_strictMono p profile initial a b pre before
  omega

#print axioms matrix_tile_arrival_clock_strictMono
#print axioms matrix_tile_copy_clock_strictMono
end HopperMatmulParam.Witness
