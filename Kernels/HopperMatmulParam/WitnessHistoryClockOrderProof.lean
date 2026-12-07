import Kernels.HopperMatmulParam.WitnessPhaseSlotClockKeyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_init_id_clock_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) :
    matrixGraphClockKey p profile initial a b pre w (matrixInitId p profile initial a b pre stage) =
      matrixSourceClockKey p profile initial a b pre (coord p 0) (8+stage.val) 0 false := by
  have here := matrix_event_id_here p profile initial a b pre _
    (matrix_initializer_event_mem p profile initial a b pre stage) w
  change (w.graph (matrixObserved p profile initial a b pre)).event?
    (matrixInitId p profile initial a b pre stage) = _ at here
  rw [matrix_graph_clock_key_program p profile initial a b pre w _ _ _ here rfl]
  simp only [matrixOriginClockKey,matrixInitEvent,matrix_owner_coord]

theorem matrix_init_key_before_arrival
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) (tile : Fin p.slices.toNat) :
    (matrixGraphClockKey p profile initial a b pre w (matrixInitId p profile initial a b pre stage)).Before
      (matrixArrivalKey p profile initial a b pre tile) := by
  rw [matrix_init_id_clock_key]
  apply matrix_source_key_instruction_increase p profile initial a b pre (coord p 0) _ _ _ _ false false
  have lower := matrix_tile_arrival_clock_lower p profile initial a b pre tile
  have stageBound := stage.isLt
  change 8+stage.val < matrixTileArrivalClock p profile initial a b pre tile
  omega

theorem matrix_init_key_before_phase_slot
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    (matrixGraphClockKey p profile initial a b pre w (matrixInitId p profile initial a b pre stage)).Before
      (matrixGraphClockKey p profile initial a b pre w (matrixPhaseSlotId p profile initial a b pre stage phase slot)) :=
  clock_key_before_then_not_after
    (matrix_init_key_before_arrival p profile initial a b pre w stage (stageTile p stage phase))
    (matrix_phase_key_lower p profile initial a b pre w stage phase slot)

/-- The ORIGINAL history, including all 128 actual wait IDs, is monotone
under the common source-derived key. Wait keys may be equal; no new event
order is inferred from their enumeration. -/
theorem matrix_stage_history_clock_monotone
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) (first last firstId lastId : Nat)
    (firstPosition : (matrixStageHistory p profile initial a b pre stage)[first]? = some firstId)
    (lastPosition : (matrixStageHistory p profile initial a b pre stage)[last]? = some lastId)
    (before : first ≤ last) :
    (matrixGraphClockKey p profile initial a b pre w firstId).NotAfter
      (matrixGraphClockKey p profile initial a b pre w lastId) := by
  by_cases lastZero : last = 0
  · subst last
    have firstZero : first = 0 := by omega
    subst first
    have same := Option.some.inj (firstPosition.symm.trans lastPosition)
    rw [same]
    exact clock_key_not_after_refl _
  · have lastBound := (List.getElem?_eq_some_iff.mp lastPosition).1
    obtain ⟨lastPhase,lastSlot,lastIndex,lastHere⟩ :=
      matrix_history_positive_index p profile initial a b pre stage last (by omega) lastBound
    have lastIdEq := Option.some.inj (lastPosition.symm.trans lastHere)
    rw [lastIdEq]
    by_cases firstZero : first = 0
    · subst first
      have initHere : (matrixStageHistory p profile initial a b pre stage)[0]? =
          some (matrixInitId p profile initial a b pre stage) := rfl
      have firstIdEq := Option.some.inj (firstPosition.symm.trans initHere)
      rw [firstIdEq]
      exact clock_key_before_not_after (matrix_init_key_before_phase_slot p profile initial a b pre w stage lastPhase lastSlot)
    · have firstBound := (List.getElem?_eq_some_iff.mp firstPosition).1
      obtain ⟨firstPhase,firstSlot,firstIndex,firstHere⟩ :=
        matrix_history_positive_index p profile initial a b pre stage first (by omega) firstBound
      have firstIdEq := Option.some.inj (firstPosition.symm.trans firstHere)
      rw [firstIdEq]
      have phaseOrder : firstPhase.val ≤ lastPhase.val := by
        have firstInside := firstSlot.isLt
        have lastInside := lastSlot.isLt
        omega
      rcases Nat.lt_or_eq_of_le phaseOrder with earlier | same
      · exact clock_key_before_not_after (matrix_phase_slot_keys_cross p profile initial a b pre w stage
          firstPhase lastPhase firstSlot lastSlot earlier)
      · have phases : firstPhase = lastPhase := Fin.ext same
        subst lastPhase
        have slots : firstSlot ≤ lastSlot := by
          change firstSlot.val ≤ lastSlot.val
          omega
        exact matrix_phase_slot_keys_monotone p profile initial a b pre w stage firstPhase firstSlot lastSlot slots

theorem matrix_matching_clock_monotone
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (object : PhysicalByte) (first last firstId lastId : Nat)
    (firstPosition : ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre) object first firstId)
    (lastPosition : ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre) object last lastId)
    (before : first ≤ last) :
    (matrixGraphClockKey p profile initial a b pre w firstId).NotAfter
      (matrixGraphClockKey p profile initial a b pre w lastId) := by
  obtain ⟨stage,rfl,firstHere⟩ := matrix_matching_position_stage p profile initial a b pre object first firstId firstPosition
  have lastHere : (matrixStageHistory p profile initial a b pre stage)[last]? = some lastId := by
    simpa only [ExecutionGraph.mbarrierPosition,matrix_matching_history] using lastPosition
  exact matrix_stage_history_clock_monotone p profile initial a b pre w stage first last firstId lastId firstHere lastHere before

#print axioms matrix_init_key_before_arrival
#print axioms matrix_stage_history_clock_monotone
#print axioms matrix_matching_clock_monotone
end HopperMatmulParam.Witness
