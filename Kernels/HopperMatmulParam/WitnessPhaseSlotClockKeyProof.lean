import Kernels.HopperMatmulParam.WitnessPhaseClockKeyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_phase_slot_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage phase slot) =
      (matrixPhaseKeyTable p profile initial a b pre (stageTile p stage phase))[min slot.val 3]'(by
        change min slot.val 3 < 4; omega) := by
  by_cases zero : slot.val = 0
  · simp [matrixPhaseSlotId,zero,matrixPhaseKeyTable,matrix_arrival_id_key]
  · by_cases one : slot.val = 1
    · simp [matrixPhaseSlotId,zero,one,matrixPhaseKeyTable,matrix_copy_id_key]
    · by_cases two : slot.val = 2
      · simp [matrixPhaseSlotId,zero,one,two,matrixPhaseKeyTable,matrix_copy_id_key]
      · have minimum : min slot.val 3 = 3 := Nat.min_eq_right (by omega)
        simp [matrixPhaseSlotId,zero,one,two,minimum,matrixPhaseKeyTable,matrix_wait_id_clock_key,matrixWaitKey]

theorem matrix_phase_table_key_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (tile : Fin p.slices.toNat) (first last : Fin 4) (before : first ≤ last) :
    ((matrixPhaseKeyTable p profile initial a b pre tile)[first.val]'(by change first.val < 4; exact first.isLt)).NotAfter
      ((matrixPhaseKeyTable p profile initial a b pre tile)[last.val]'(by change last.val < 4; exact last.isLt)) := by
  rcases lt_or_eq_of_le before with earlier | same
  · exact clock_key_before_not_after
      ((matrix_phase_key_table_ordered p profile initial a b pre tile).rel_getElem_of_lt _ _ earlier)
  · cases same
    exact clock_key_not_after_refl _

theorem matrix_phase_slot_keys_monotone
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (stage : Fin 2) (phase : Fin (stageTileCount p stage))
    (first last : Fin 131) (before : first ≤ last) :
    (matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage phase first)).NotAfter
      (matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage phase last)) := by
  rw [matrix_phase_slot_clock_key,matrix_phase_slot_clock_key]
  exact matrix_phase_table_key_order p profile initial a b pre (stageTile p stage phase)
    ⟨min first.val 3,by omega⟩ ⟨min last.val 3,by omega⟩ (by change min first.val 3 ≤ min last.val 3; have ordered : first.val ≤ last.val := before; omega)

theorem matrix_phase_key_lower
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    (matrixArrivalKey p profile initial a b pre (stageTile p stage phase)).NotAfter
      (matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage phase slot)) := by
  have lower := matrix_phase_slot_keys_monotone p profile initial a b pre w stage phase 0 slot (by omega)
  simpa only [matrixPhaseSlotId,Fin.val_zero,↓reduceIte,matrix_arrival_id_key] using lower

theorem matrix_phase_key_upper
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    (matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage phase slot)).NotAfter
      (matrixWaitKey p (stageTile p stage phase)) := by
  rw [matrix_phase_slot_clock_key]
  have upper := matrix_phase_table_key_order p profile initial a b pre (stageTile p stage phase)
    ⟨min slot.val 3,by omega⟩ 3 (Nat.min_le_right _ _)
  exact upper

theorem matrix_phase_release_key_before_wait
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (stage : Fin 2) (phase : Fin (stageTileCount p stage))
    (slot : Fin 131) (release : slot.val < 3) :
    (matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage phase slot)).Before
      (matrixWaitKey p (stageTile p stage phase)) := by
  rw [matrix_phase_slot_clock_key]
  exact (matrix_phase_key_table_ordered p profile initial a b pre (stageTile p stage phase)).rel_getElem_of_lt
    (show min slot.val 3 < (matrixPhaseKeyTable p profile initial a b pre (stageTile p stage phase)).length from by
      change min slot.val 3 < 4; omega)
    (show 3 < (matrixPhaseKeyTable p profile initial a b pre (stageTile p stage phase)).length from by change 3 < 4; decide)
    (by omega : min slot.val 3 < 3)

theorem matrix_phase_wait_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (stage : Fin 2) (phase : Fin (stageTileCount p stage))
    (slot : Fin 131) (wait : 3 ≤ slot.val) :
    matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage phase slot) =
      matrixWaitKey p (stageTile p stage phase) := by
  rw [matrix_phase_slot_clock_key]
  have minimum : min slot.val 3 = 3 := Nat.min_eq_right wait
  simp only [minimum,matrixPhaseKeyTable,List.getElem_cons_succ,List.getElem_cons_zero]

theorem matrix_wait_keys_monotone (p : Params) (first last : Fin p.slices.toNat) (before : first ≤ last) :
    (matrixWaitKey p first).NotAfter (matrixWaitKey p last) := by
  have ordered : first.val ≤ last.val := before
  rcases Nat.lt_or_eq_of_le ordered with earlier | same
  · apply Or.inl
    change first.val+1 < last.val+1
    omega
  · have equal : first = last := Fin.ext same
    cases equal
    exact clock_key_not_after_refl _


theorem matrix_phase_slot_keys_cross
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (w : ConsistencyWitness) (stage : Fin 2)
    (first last : Fin (stageTileCount p stage)) (firstSlot lastSlot : Fin 131) (before : first < last) :
    (matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage first firstSlot)).Before
      (matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage last lastSlot)) := by
  have lower := matrix_phase_key_upper p profile initial a b pre w stage first firstSlot
  have cross := matrix_wait_key_before_later_arrival p profile initial a b pre
    (stageTile p stage first) (stageTile p stage last) (by
      change 2*first.val+stage.val+2 ≤ 2*last.val+stage.val
      have ordered : first.val < last.val := before
      omega)
  have upper := matrix_phase_key_lower p profile initial a b pre w stage last lastSlot
  exact clock_key_before_then_not_after (clock_key_not_after_then_before lower cross) upper

#print axioms matrix_phase_slot_clock_key
#print axioms matrix_phase_slot_keys_monotone
#print axioms matrix_phase_release_key_before_wait
#print axioms matrix_phase_slot_keys_cross
end HopperMatmulParam.Witness
