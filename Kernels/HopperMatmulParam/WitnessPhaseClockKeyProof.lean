import Kernels.HopperMatmulParam.WitnessWaitClockKeyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem clock_key_before_not_after {first last : MatrixClockKey} (before : first.Before last) :
    first.NotAfter last := by
  simp only [MatrixClockKey.Before,MatrixClockKey.NotAfter] at *
  omega

theorem clock_key_not_after_refl (key : MatrixClockKey) : key.NotAfter key := by
  simp [MatrixClockKey.NotAfter]

theorem clock_key_before_then_not_after {first middle last : MatrixClockKey}
    (before : first.Before middle) (after : middle.NotAfter last) : first.Before last := by
  simp only [MatrixClockKey.Before,MatrixClockKey.NotAfter] at *
  omega

theorem clock_key_not_after_then_before {first middle last : MatrixClockKey}
    (before : first.NotAfter middle) (after : middle.Before last) : first.Before last := by
  simp only [MatrixClockKey.Before,MatrixClockKey.NotAfter] at *
  omega

theorem clock_key_before_not_reverse {first last : MatrixClockKey}
    (before : first.Before last) (reverse : last.NotAfter first) : False := by
  simp only [MatrixClockKey.Before,MatrixClockKey.NotAfter] at *
  omega

noncomputable def matrixArrivalKey
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) : MatrixClockKey :=
  matrixSourceClockKey p profile initial a b pre (coord p 0)
    (matrixTileArrivalClock p profile initial a b pre tile) 0 false

noncomputable def matrixCopyKey
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) (role : Fin 2) : MatrixClockKey :=
  matrixSourceClockKey p profile initial a b pre (coord p 0)
    (matrixTileCopyClock p profile initial a b pre tile role) 0 true

def matrixWaitKey (p : Params) (tile : Fin p.slices.toNat) : MatrixClockKey :=
  (tile.val+1,-10,0,0)

theorem matrix_arrival_id_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (tile : Fin p.slices.toNat) :
    matrixGraphClockKey p profile initial a b pre w (matrixTileArrivalId p profile initial a b pre tile) =
      matrixArrivalKey p profile initial a b pre tile := by
  have here := matrix_event_id_here p profile initial a b pre _
    (matrix_tile_arrival_event_mem p profile initial a b pre tile) w
  change (w.graph (matrixObserved p profile initial a b pre)).event?
    (matrixTileArrivalId p profile initial a b pre tile) = _ at here
  rw [matrix_graph_clock_key_program p profile initial a b pre w _ _ _ here
    (matrix_tile_arrival_origin p profile initial a b pre tile)]
  simp only [matrixOriginClockKey,matrix_owner_coord,matrixArrivalKey]

theorem matrix_copy_id_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (tile : Fin p.slices.toNat) (role : Fin 2) :
    matrixGraphClockKey p profile initial a b pre w (matrixTileCopyId p profile initial a b pre tile role) =
      matrixCopyKey p profile initial a b pre tile role := by
  have here := matrix_event_id_here p profile initial a b pre _
    (matrix_tile_copy_event_mem p profile initial a b pre tile role) w
  change (w.graph (matrixObserved p profile initial a b pre)).event?
    (matrixTileCopyId p profile initial a b pre tile role) = _ at here
  rw [matrix_graph_clock_key_async p profile initial a b pre w _ _ _ _ _ _ here
    (matrix_tile_copy_origin p profile initial a b pre tile role)]
  simp only [matrix_owner_coord,matrixCopyKey]

theorem matrix_tile_copy_before_wait_clock
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) (role : Fin 2) :
    matrixTileCopyClock p profile initial a b pre tile role <
      matrixWaitClock p profile initial a b pre (coord p 0) tile := by
  by_cases small : tile.val < 2
  · have lower := matrix_object_clock_lower p profile initial a b pre (coord p 0) tile
    change 25 ≤ matrixWaitClock p profile initial a b pre (coord p 0) tile at lower
    simp only [matrixTileCopyClock,matrixTileArrivalClock,small,↓reduceDIte]
    have roleBound := role.isLt
    omega
  · let origin := refillSourceIndex p tile small
    have inside : origin.val+2 < p.slices.toNat := by
      dsimp only [origin,refillSourceIndex]
      have bound := tile.isLt
      omega
    have earlier : origin < tile := by change tile.val-2 < tile.val; omega
    have spaced := matrix_wait_clock_strong_spaced p profile initial a b pre (coord p 0) origin tile earlier
    have clock := matrix_refill_clock_of_active p profile initial a b pre origin inside
    change matrixRefillClock p profile initial a b pre origin =
      matrixWaitClock p profile initial a b pre (coord p 0) origin+16 at clock
    simp only [matrixTileCopyClock,matrixTileArrivalClock,small,↓reduceDIte]
    change matrixRefillClock p profile initial a b pre origin+1+role.val < _
    have roleBound := role.isLt
    omega

theorem matrix_arrival_key_before_copy
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) (role : Fin 2) :
    (matrixArrivalKey p profile initial a b pre tile).Before (matrixCopyKey p profile initial a b pre tile role) := by
  apply matrix_source_key_instruction_increase p profile initial a b pre (coord p 0) _ _ _ _ false true
  unfold matrixTileCopyClock
  omega

theorem matrix_copy_a_key_before_b
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) :
    (matrixCopyKey p profile initial a b pre tile 0).Before (matrixCopyKey p profile initial a b pre tile 1) := by
  apply matrix_source_key_instruction_increase p profile initial a b pre (coord p 0) _ _ _ _ true true
  simp only [matrixTileCopyClock,Fin.val_zero,Fin.val_one]
  omega

theorem matrix_copy_key_before_wait
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) (role : Fin 2) :
    (matrixCopyKey p profile initial a b pre tile role).Before (matrixWaitKey p tile) := by
  have before := matrix_source_key_instruction_increase p profile initial a b pre (coord p 0)
    _ _ 0 0 true false (matrix_tile_copy_before_wait_clock p profile initial a b pre tile role)
  rw [matrix_source_wait_key] at before
  exact before

theorem matrix_arrival_key_before_wait
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) :
    (matrixArrivalKey p profile initial a b pre tile).Before (matrixWaitKey p tile) :=
  clock_key_before_transitive (matrix_arrival_key_before_copy p profile initial a b pre tile 0)
    (matrix_copy_key_before_wait p profile initial a b pre tile 0)

theorem matrix_wait_key_before_later_arrival
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (first last : Fin p.slices.toNat) (later : first.val+2 ≤ last.val) :
    (matrixWaitKey p first).Before (matrixArrivalKey p profile initial a b pre last) := by
  have before := matrix_source_key_instruction_increase p profile initial a b pre (coord p 0)
    _ _ 0 0 false false (matrix_wait_before_later_arrival p profile initial a b pre first last later)
  rw [matrix_source_wait_key] at before
  exact before

/-- Four distinct positions suffice to describe key order; the 128 real
wait IDs remain in the actual history and all have its fourth key. -/
noncomputable def matrixPhaseKeyTable
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) : List MatrixClockKey :=
  [matrixArrivalKey p profile initial a b pre tile,
   matrixCopyKey p profile initial a b pre tile 0,
   matrixCopyKey p profile initial a b pre tile 1,matrixWaitKey p tile]

theorem matrix_phase_key_table_ordered
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) :
    (matrixPhaseKeyTable p profile initial a b pre tile).Pairwise MatrixClockKey.Before := by
  have ab := matrix_arrival_key_before_copy p profile initial a b pre tile 0
  have ac := matrix_arrival_key_before_copy p profile initial a b pre tile 1
  have ad := matrix_arrival_key_before_wait p profile initial a b pre tile
  have bc := matrix_copy_a_key_before_b p profile initial a b pre tile
  have bd := matrix_copy_key_before_wait p profile initial a b pre tile 0
  have cd := matrix_copy_key_before_wait p profile initial a b pre tile 1
  apply List.Pairwise.cons
  · intro key member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · exact ab
    · exact ac
    · exact ad
  · apply List.Pairwise.cons
    · intro key member
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl | rfl
      · exact bc
      · exact bd
    · apply List.Pairwise.cons
      · intro key member
        have equal := List.mem_singleton.mp member
        subst key
        exact cd
      · simp

#print axioms matrix_tile_copy_before_wait_clock
#print axioms matrix_phase_key_table_ordered
#print axioms matrix_wait_key_before_later_arrival
end HopperMatmulParam.Witness
