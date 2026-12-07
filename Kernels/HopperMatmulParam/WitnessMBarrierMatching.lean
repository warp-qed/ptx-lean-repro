import Kernels.HopperMatmulParam.WitnessHistoryNodupProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_phase_slot_stage_unique
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (firstStage lastStage : Fin 2)
    (firstPhase : Fin (stageTileCount p firstStage)) (lastPhase : Fin (stageTileCount p lastStage))
    (firstSlot lastSlot : Fin 131)
    (same : matrixPhaseSlotId p profile initial a b pre firstStage firstPhase firstSlot =
      matrixPhaseSlotId p profile initial a b pre lastStage lastPhase lastSlot) :
    firstStage = lastStage := by
  have firstHere := matrix_phase_slot_record p profile initial a b pre w firstStage firstPhase firstSlot
  have lastHere := matrix_phase_slot_record p profile initial a b pre w lastStage lastPhase lastSlot
  rw [same] at firstHere
  have records := Option.some.inj (firstHere.symm.trans lastHere)
  have addressEq := congrArg
    (fun record => (w.graph (matrixObserved p profile initial a b pre)).layout record.address) records
  rw [matrix_phase_record_layout,matrix_phase_record_layout] at addressEq
  exact stage_object_injective (Option.some.inj addressEq)

theorem matrix_phase_slot_phase_unique
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (firstStage lastStage : Fin 2)
    (firstPhase : Fin (stageTileCount p firstStage)) (lastPhase : Fin (stageTileCount p lastStage))
    (firstSlot lastSlot : Fin 131)
    (same : matrixPhaseSlotId p profile initial a b pre firstStage firstPhase firstSlot =
      matrixPhaseSlotId p profile initial a b pre lastStage lastPhase lastSlot) :
    firstPhase.val = lastPhase.val := by
  have stages := matrix_phase_slot_stage_unique p profile initial a b pre w
    firstStage lastStage firstPhase lastPhase firstSlot lastSlot same
  subst lastStage
  have keys := @matrix_phase_slot_ids_injective p profile initial a b pre w firstStage
    (firstPhase,firstSlot) (lastPhase,lastSlot) same
  exact congrArg (fun key => key.1.val) keys

/-- This selects a phase only from ACTUAL history event IDs. Exact recovery
below checks that the choice cannot confuse either stage or source phase. -/
noncomputable def matrixSelectedPhase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (id : Nat) : Nat := by
  classical
  exact if found : ∃ (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131),
      matrixPhaseSlotId p profile initial a b pre stage phase slot = id then
    (Classical.choose (Classical.choose_spec found)).val else 0

theorem matrix_selected_phase_at
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    matrixSelectedPhase p profile initial a b pre
      (matrixPhaseSlotId p profile initial a b pre stage phase slot) = phase.val := by
  classical
  have found : ∃ (otherStage : Fin 2) (otherPhase : Fin (stageTileCount p otherStage))
      (otherSlot : Fin 131), matrixPhaseSlotId p profile initial a b pre otherStage otherPhase otherSlot =
        matrixPhaseSlotId p profile initial a b pre stage phase slot := ⟨stage,phase,slot,rfl⟩
  simp only [matrixSelectedPhase,dif_pos found]
  let otherStage := Classical.choose found
  let otherPhase := Classical.choose (Classical.choose_spec found)
  let otherSlot := Classical.choose (Classical.choose_spec (Classical.choose_spec found))
  have same : matrixPhaseSlotId p profile initial a b pre otherStage otherPhase otherSlot =
      matrixPhaseSlotId p profile initial a b pre stage phase slot :=
    Classical.choose_spec (Classical.choose_spec (Classical.choose_spec found))
  exact matrix_phase_slot_phase_unique p profile initial a b pre w
    otherStage stage otherPhase phase otherSlot slot same

/-- Proposed matching for the SAME matrix execution; no constructor here
asserts MBarrierProtocol, causality compatibility, or Consistent. -/
noncomputable def matrixMBarrierMatching
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) : MBarrierMatching :=
  { history := fun object =>
      if object = stageObject 0 then matrixStageHistory p profile initial a b pre 0
      else if object = stageObject 1 then matrixStageHistory p profile initial a b pre 1 else []
    state := fun object index =>
      if object = stageObject 0 ∨ object = stageObject 1 then matrixStageState index else .initial
    selectedPhase := matrixSelectedPhase p profile initial a b pre }

#print axioms matrix_phase_slot_stage_unique
#print axioms matrix_selected_phase_at
end HopperMatmulParam.Witness
