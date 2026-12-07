import Kernels.HopperMatmulParam.WitnessHistoryIndexProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_init_id_record
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) :
    (w.graph (matrixObserved p profile initial a b pre)).mbarrier?
      (matrixInitId p profile initial a b pre stage) =
        some ⟨objectAddress p (coord p 0) stage,.relaxed,.cta,.initialize .v0 1⟩ := by
  have here := matrix_event_id_here p profile initial a b pre _
    (matrix_initializer_event_mem p profile initial a b pre stage) w
  change (w.graph (matrixObserved p profile initial a b pre)).event?
    (matrixInitId p profile initial a b pre stage) = _ at here
  simp [ExecutionGraph.mbarrier?,here,matrixInitEvent]

theorem matrix_phase_record_layout
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) (phase : Nat) (slot : Fin 131) :
    (w.graph (matrixObserved p profile initial a b pre)).layout
      (matrixPhaseRecord p stage phase slot).address = some (stageObject stage) := by
  unfold matrixPhaseRecord
  split_ifs <;> exact barrier_object_layout p initial (coord p 0) stage

/-- Every entry of the actual stage history resolves to a real, qualified
record on that physical opaque object, and its state transition succeeds in
the COMMON lifecycle semantics. Global selectedPhase, coverage and order are
additional obligations of the final MBarrierProtocol, not inferred here. -/
theorem matrix_stage_history_replay
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) (index id : Nat)
    (position : (matrixStageHistory p profile initial a b pre stage)[index]? = some id) :
    ∃ record,
      (w.graph (matrixObserved p profile initial a b pre)).mbarrier? id = some record ∧
      (w.graph (matrixObserved p profile initial a b pre)).layout record.address = some (stageObject stage) ∧
      record.qualifiersValid ∧
      (matrixStageState index).apply ((index-1)/131) record.operation =
        .ok (matrixStageState (index+1)) := by
  by_cases first : index = 0
  · subst index
    have initialHere : (matrixStageHistory p profile initial a b pre stage)[0]? =
        some (matrixInitId p profile initial a b pre stage) := rfl
    have idEq := Option.some.inj (position.symm.trans initialHere)
    subst id
    refine ⟨⟨objectAddress p (coord p 0) stage,.relaxed,.cta,.initialize .v0 1⟩,
      matrix_init_id_record p profile initial a b pre w stage,
      barrier_object_layout p initial (coord p 0) stage,?_,?_⟩
    · simp [MBarrierRecord.qualifiersValid]
    · exact matrix_stage_initial_transition
  · have bound := (List.getElem?_eq_some_iff.mp position).1
    rw [matrix_stage_history_length] at bound
    let phase : Fin (stageTileCount p stage) := ⟨(index-1)/131,by omega⟩
    let slot : Fin 131 := ⟨(index-1)%131,Nat.mod_lt _ (by decide)⟩
    have indexEq : index = 1+131*phase.val+slot.val := by
      dsimp only [phase,slot]
      omega
    have actual := matrix_stage_history_phase_get p profile initial a b pre stage phase slot
    have positionEq : (matrixStageHistory p profile initial a b pre stage)[index]? =
        some (matrixPhaseSlotId p profile initial a b pre stage phase slot) := by
      rw [indexEq]
      exact actual
    have idEq := Option.some.inj (position.symm.trans positionEq)
    subst id
    refine ⟨matrixPhaseRecord p stage phase.val slot,
      matrix_phase_slot_record p profile initial a b pre w stage phase slot,
      matrix_phase_record_layout p profile initial a b pre w stage phase.val slot,
      matrix_phase_record_qualifiers p stage phase.val slot,?_⟩
    have atIndex := congrArg matrixStageState indexEq
    have atNext := congrArg (fun n => matrixStageState (n+1)) indexEq
    change (matrixStageState index).apply phase.val
      (matrixPhaseRecord p stage phase.val slot).operation = .ok (matrixStageState (index+1))
    rw [atIndex,atNext,matrix_phase_record_operation]
    exact matrix_stage_phase_transition phase.val slot

#print axioms matrix_stage_history_replay
end HopperMatmulParam.Witness
