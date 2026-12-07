import Kernels.HopperMatmulParam.WitnessStageTransitionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem original_map_transfer_bytes (p : Params) (role : Fin 2) :
    (inputMap p role).transferBytes = if role.val = 0 then 2048 else 256 := by
  unfold TensorMap2D.transferBytes
  rw [original_map_element_count]
  fin_cases role <;> rfl

noncomputable def matrixPhaseSlotId
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) : Nat :=
  let tile := stageTile p stage phase
  if slot.val = 0 then matrixTileArrivalId p profile initial a b pre tile
  else if slot.val = 1 then matrixTileCopyId p profile initial a b pre tile 0
  else if slot.val = 2 then matrixTileCopyId p profile initial a b pre tile 1
  else matrixWaitId p profile initial a b pre (coord p ⟨slot.val-3,by have bound := slot.isLt; omega⟩) tile

def matrixPhaseRecord (p : Params) (stage : Fin 2) (phase : Nat) (slot : Fin 131) : MBarrierRecord :=
  if slot.val = 0 then ⟨objectAddress p (coord p 0) stage,.release,.cta,
    .update (.arrive 1 false 2304 false) none⟩
  else if slot.val = 1 then ⟨objectAddress p (coord p 0) stage,.release,.cluster,.update (.completeTx 2048) none⟩
  else if slot.val = 2 then ⟨objectAddress p (coord p 0) stage,.release,.cluster,.update (.completeTx 256) none⟩
  else ⟨objectAddress p (coord p 0) stage,.acquire,.cta,.wait (phaseWait phase)⟩

theorem matrix_phase_record_operation (p : Params) (stage : Fin 2) (phase : Nat) (slot : Fin 131) :
    (matrixPhaseRecord p stage phase slot).operation = matrixPhaseOperation phase slot := by
  simp only [matrixPhaseRecord,matrixPhaseOperation]
  split_ifs <;> rfl

theorem matrix_phase_record_qualifiers (p : Params) (stage : Fin 2) (phase : Nat) (slot : Fin 131) :
    (matrixPhaseRecord p stage phase slot).qualifiersValid := by
  simp only [matrixPhaseRecord]
  split_ifs <;> simp [MBarrierRecord.qualifiersValid,phaseWait]

theorem matrix_phase_slot_record
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    (w.graph (matrixObserved p profile initial a b pre)).mbarrier?
      (matrixPhaseSlotId p profile initial a b pre stage phase slot) =
        some (matrixPhaseRecord p stage phase.val slot) := by
  let tile := stageTile p stage phase
  by_cases first : slot.val = 0
  · have here := matrix_event_id_here p profile initial a b pre _
      (matrix_tile_arrival_event_mem p profile initial a b pre tile) w
    change (w.graph (matrixObserved p profile initial a b pre)).event?
      (matrixTileArrivalId p profile initial a b pre tile) = _ at here
    dsimp only [tile] at here
    simp [matrixPhaseSlotId,matrixPhaseRecord,first,ExecutionGraph.mbarrier?,here,
      matrix_tile_arrival_kind,stage_tile_stage] <;> rfl
  · by_cases second : slot.val = 1
    · have here := matrix_event_id_here p profile initial a b pre _
        (matrix_tile_copy_event_mem p profile initial a b pre tile 0) w
      change (w.graph (matrixObserved p profile initial a b pre)).event?
        (matrixTileCopyId p profile initial a b pre tile 0) = _ at here
      dsimp only [tile] at here
      simp [matrixPhaseSlotId,matrixPhaseRecord,first,second,ExecutionGraph.mbarrier?,here,
        matrix_tile_copy_kind,stage_tile_stage,original_map_transfer_bytes] <;> rfl
    · by_cases third : slot.val = 2
      · have here := matrix_event_id_here p profile initial a b pre _
          (matrix_tile_copy_event_mem p profile initial a b pre tile 1) w
        change (w.graph (matrixObserved p profile initial a b pre)).event?
          (matrixTileCopyId p profile initial a b pre tile 1) = _ at here
        dsimp only [tile] at here
        simp [matrixPhaseSlotId,matrixPhaseRecord,first,second,third,ExecutionGraph.mbarrier?,here,
          matrix_tile_copy_kind,stage_tile_stage,original_map_transfer_bytes] <;> rfl
      · let lane : Fin 128 := ⟨slot.val-3,by have bound := slot.isLt; omega⟩
        have here := matrix_wait_id_here p profile initial a b pre w (coord p lane) tile
        dsimp only [tile,lane] at here
        simp [matrixPhaseSlotId,matrixPhaseRecord,first,second,third,ExecutionGraph.mbarrier?,here,
          matrix_wait_kind,stage_tile_stage,stage_tile_phase] <;> rfl

#print axioms matrix_phase_slot_record
#print axioms matrix_phase_record_qualifiers
end HopperMatmulParam.Witness
