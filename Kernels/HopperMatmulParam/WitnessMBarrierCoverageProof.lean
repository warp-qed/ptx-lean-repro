import Kernels.HopperMatmulParam.WitnessObjectGraphFamilyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_phase_slot_position
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre)
      (stageObject stage) (1+131*phase.val+slot.val)
      (matrixPhaseSlotId p profile initial a b pre stage phase slot) := by
  change ((matrixMBarrierMatching p profile initial a b pre).history (stageObject stage))[_]? = _
  rw [matrix_matching_history]
  exact matrix_stage_history_phase_get p profile initial a b pre stage phase slot

theorem matrix_family_position
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (event : Event SymbolicByte) (family : MatrixObjectEvent p profile initial a b pre event) :
    ∃ stage : Fin 2, ∃ index,
      ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre)
        (stageObject stage) index (matrixEventId p profile initial a b pre event) := by
  cases family with
  | «initialize» stage =>
    refine ⟨stage,0,?_⟩
    change ((matrixMBarrierMatching p profile initial a b pre).history (stageObject stage))[0]? = _
    rw [matrix_matching_history]
    rfl
  | arrive tile =>
    obtain ⟨phase,equal⟩ := stage_tile_covers p (tileStage tile.val) tile rfl
    have position := matrix_phase_slot_position p profile initial a b pre (tileStage tile.val) phase 0
    refine ⟨tileStage tile.val,1+131*phase.val,?_⟩
    simpa only [matrixPhaseSlotId,Fin.val_zero,Nat.reduceEqDiff,↓reduceIte,equal,Nat.add_zero,
      matrixTileArrivalId] using position
  | completeCopy tile role =>
    obtain ⟨phase,equal⟩ := stage_tile_covers p (tileStage tile.val) tile rfl
    let slot : Fin 131 := ⟨1+role.val,by have bound := role.isLt; omega⟩
    have position := matrix_phase_slot_position p profile initial a b pre (tileStage tile.val) phase slot
    refine ⟨tileStage tile.val,1+131*phase.val+slot.val,?_⟩
    fin_cases role <;>
      simpa [matrixPhaseSlotId,slot,equal,matrixTileCopyId] using position
  | wait thread tile =>
    obtain ⟨phase,equal⟩ := stage_tile_covers p (tileStage tile.val) tile rfl
    let slot : Fin 131 := ⟨3+thread.localThread.x.val,by have bound := thread.localThread.x.isLt; change thread.localThread.x.val < 128 at bound; omega⟩
    have first : slot.val ≠ 0 := by dsimp only [slot]; omega
    have second : slot.val ≠ 1 := by dsimp only [slot]; omega
    have third : slot.val ≠ 2 := by dsimp only [slot]; omega
    have lane : (⟨slot.val-3,by have bound := slot.isLt; omega⟩:Fin 128) = thread.localThread.x :=
      Fin.ext (by dsimp only [slot]; omega)
    have position := matrix_phase_slot_position p profile initial a b pre (tileStage tile.val) phase slot
    refine ⟨tileStage tile.val,1+131*phase.val+slot.val,?_⟩
    simpa only [matrixPhaseSlotId,first,second,third,↓reduceIte,equal,lane,thread_is_coord,
      matrixWaitId] using position

theorem matrix_matching_covers
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (record : MBarrierRecord)
    (found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record) :
    ∃ object index, (w.graph (matrixObserved p profile initial a b pre)).layout record.address = some object ∧
      ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre) object index id := by
  obtain ⟨event,here,kind,family⟩ := matrix_graph_object_event_family p profile initial a b pre w id record found
  have idEq := matrix_family_event_id_unique p profile initial a b pre w id event here family
  obtain ⟨stage,index,position⟩ := matrix_family_position p profile initial a b pre event family
  rw [←idEq] at position
  obtain ⟨actual,actualHere,layout,qualifiers⟩ :=
    matrix_matching_entries p profile initial a b pre w (stageObject stage) index id position
  have recordEq := Option.some.inj (actualHere.symm.trans found)
  exact ⟨stageObject stage,index,by simpa only [recordEq] using layout,position⟩

#print axioms matrix_family_position
#print axioms matrix_matching_covers
end HopperMatmulParam.Witness
