import Kernels.HopperMatmulParam.WitnessHistoryReplayProof
import Kernels.HopperMatmulParam.WitnessHistoryDistinctProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_history_positive_index
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) (index : Nat) (positive : 0 < index)
    (bound : index < (matrixStageHistory p profile initial a b pre stage).length) :
    ∃ (phase : Fin (stageTileCount p stage)) (slot : Fin 131),
      index = 1+131*phase.val+slot.val ∧
      (matrixStageHistory p profile initial a b pre stage)[index]? =
        some (matrixPhaseSlotId p profile initial a b pre stage phase slot) := by
  rw [matrix_stage_history_length] at bound
  let phase : Fin (stageTileCount p stage) := ⟨(index-1)/131,by omega⟩
  let slot : Fin 131 := ⟨(index-1)%131,Nat.mod_lt _ (by decide)⟩
  have indexEq : index = 1+131*phase.val+slot.val := by dsimp only [phase,slot]; omega
  refine ⟨phase,slot,indexEq,?_⟩
  rw [indexEq]
  exact matrix_stage_history_phase_get p profile initial a b pre stage phase slot

theorem matrix_init_ne_phase_slot
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2)
    (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    matrixInitId p profile initial a b pre stage ≠
      matrixPhaseSlotId p profile initial a b pre stage phase slot := by
  intro same
  have first := matrix_init_id_record p profile initial a b pre w stage
  have last := matrix_phase_slot_record p profile initial a b pre w stage phase slot
  rw [same] at first
  have operations := congrArg MBarrierRecord.operation (Option.some.inj (first.symm.trans last))
  change MBarrierOperation.initialize .v0 1 = (matrixPhaseRecord p stage phase.val slot).operation at operations
  rw [matrix_phase_record_operation] at operations
  unfold matrixPhaseOperation at operations
  split_ifs at operations <;> cases operations

/-- The concrete actual-event history never duplicates an event, even across
different source phases with equal parity. No Consistent premise is used. -/
theorem matrix_stage_history_nodup
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) :
    (matrixStageHistory p profile initial a b pre stage).Nodup := by
  apply List.nodup_iff_getElem?_ne_getElem?.mpr
  intro i j before jBound same
  have iBound : i < (matrixStageHistory p profile initial a b pre stage).length := by omega
  obtain ⟨lastPhase,lastSlot,lastIndex,lastLookup⟩ :=
    matrix_history_positive_index p profile initial a b pre stage j (by omega) jBound
  by_cases first : i = 0
  · have initialLookup : (matrixStageHistory p profile initial a b pre stage)[0]? =
        some (matrixInitId p profile initial a b pre stage) := rfl
    rw [first,initialLookup,lastLookup] at same
    exact matrix_init_ne_phase_slot p profile initial a b pre w stage lastPhase lastSlot (Option.some.inj same)
  · obtain ⟨firstPhase,firstSlot,firstIndex,firstLookup⟩ :=
      matrix_history_positive_index p profile initial a b pre stage i (by omega) iBound
    rw [firstLookup,lastLookup] at same
    have keys := @matrix_phase_slot_ids_injective p profile initial a b pre w stage
      (firstPhase,firstSlot) (lastPhase,lastSlot) (Option.some.inj same)
    have phases := congrArg Prod.fst keys
    have slots := congrArg Prod.snd keys
    dsimp only [Prod.fst,Prod.snd] at phases slots
    rw [phases,slots] at firstIndex
    omega

#print axioms matrix_stage_history_nodup
end HopperMatmulParam.Witness
