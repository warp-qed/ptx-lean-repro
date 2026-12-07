import Kernels.HopperMatmulParam.WitnessMBarrierMatching
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_matching_history
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) :
    (matrixMBarrierMatching p profile initial a b pre).history (stageObject stage) =
      matrixStageHistory p profile initial a b pre stage := by
  fin_cases stage <;> simp [matrixMBarrierMatching,stageObject,barrierOffset]

theorem matrix_matching_state
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) (index : Nat) :
    (matrixMBarrierMatching p profile initial a b pre).state (stageObject stage) index =
      matrixStageState index := by
  fin_cases stage <;> simp [matrixMBarrierMatching]

theorem matrix_matching_initial
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (object : PhysicalByte) :
    (matrixMBarrierMatching p profile initial a b pre).state object 0 = MBarrierLife.initial := by
  simp only [matrixMBarrierMatching]
  split_ifs <;> rfl

theorem matrix_matching_unique_history
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (object : PhysicalByte) :
    ((matrixMBarrierMatching p profile initial a b pre).history object).Nodup := by
  by_cases first : object = stageObject 0
  · subst object
    rw [matrix_matching_history]
    exact matrix_stage_history_nodup p profile initial a b pre w 0
  · by_cases second : object = stageObject 1
    · subst object
      rw [matrix_matching_history]
      exact matrix_stage_history_nodup p profile initial a b pre w 1
    · simp [matrixMBarrierMatching,first,second]

theorem matrix_matching_position_stage
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (object : PhysicalByte) (index id : Nat)
    (position : ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre)
      object index id) :
    ∃ stage : Fin 2, object = stageObject stage ∧
      (matrixStageHistory p profile initial a b pre stage)[index]? = some id := by
  by_cases first : object = stageObject 0
  · refine ⟨0,first,?_⟩
    simpa only [ExecutionGraph.mbarrierPosition,first,matrix_matching_history] using position
  · by_cases second : object = stageObject 1
    · refine ⟨1,second,?_⟩
      simpa only [ExecutionGraph.mbarrierPosition,second,matrix_matching_history] using position
    · simp [ExecutionGraph.mbarrierPosition,matrixMBarrierMatching,first,second] at position

theorem matrix_matching_entries
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (object : PhysicalByte) (index id : Nat)
    (position : ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre)
      object index id) :
    ∃ record, (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record ∧
      (w.graph (matrixObserved p profile initial a b pre)).layout record.address = some object ∧
      record.qualifiersValid := by
  obtain ⟨stage,rfl,actual⟩ := matrix_matching_position_stage p profile initial a b pre object index id position
  obtain ⟨record,here,layout,qualifiers,transition⟩ :=
    matrix_stage_history_replay p profile initial a b pre w stage index id actual
  exact ⟨record,here,layout,qualifiers⟩

theorem matrix_matching_transition
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (object : PhysicalByte) (index id : Nat) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition (matrixMBarrierMatching p profile initial a b pre)
      object index id)
    (found : (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record) :
    ((matrixMBarrierMatching p profile initial a b pre).state object index).apply
      ((matrixMBarrierMatching p profile initial a b pre).selectedPhase id) record.operation =
        .ok ((matrixMBarrierMatching p profile initial a b pre).state object (index+1)) := by
  obtain ⟨stage,rfl,actual⟩ := matrix_matching_position_stage p profile initial a b pre object index id position
  rw [matrix_matching_state,matrix_matching_state]
  by_cases first : index = 0
  · subst index
    have initialHere : (matrixStageHistory p profile initial a b pre stage)[0]? =
        some (matrixInitId p profile initial a b pre stage) := rfl
    have idEq := Option.some.inj (actual.symm.trans initialHere)
    subst id
    have recordEq := Option.some.inj ((matrix_init_id_record p profile initial a b pre w stage).symm.trans found)
    subst record
    exact matrix_stage_initial_transition
  · have bound := (List.getElem?_eq_some_iff.mp actual).1
    obtain ⟨phase,slot,indexEq,lookup⟩ :=
      matrix_history_positive_index p profile initial a b pre stage index (by omega) bound
    have idEq := Option.some.inj (actual.symm.trans lookup)
    subst id
    have recordEq := Option.some.inj
      ((matrix_phase_slot_record p profile initial a b pre w stage phase slot).symm.trans found)
    subst record
    change (matrixStageState index).apply
      (matrixSelectedPhase p profile initial a b pre
        (matrixPhaseSlotId p profile initial a b pre stage phase slot))
      (matrixPhaseRecord p stage phase.val slot).operation = .ok (matrixStageState (index+1))
    rw [matrix_selected_phase_at p profile initial a b pre w stage phase slot]
    have atIndex := congrArg matrixStageState indexEq
    have atNext := congrArg (fun n => matrixStageState (n+1)) indexEq
    rw [atIndex,atNext,matrix_phase_record_operation]
    exact matrix_stage_phase_transition phase.val slot

#print axioms matrix_matching_unique_history
#print axioms matrix_matching_entries
#print axioms matrix_matching_transition
end HopperMatmulParam.Witness
