import Kernels.HopperMatmulParam.WitnessObjectIdProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

private def slotClass (slot : Fin 131) : Nat :=
  if slot.val = 0 then 0 else if slot.val = 1 then 1 else if slot.val = 2 then 2 else 3

private def operationClass : MBarrierOperation → Nat
  | .update (.arrive ..) _ => 0
  | .update (.completeTx bytes) _ => if bytes = 2048 then 1 else 2
  | .wait _ => 3
  | _ => 4

private theorem phase_operation_class (phase : Nat) (slot : Fin 131) :
    operationClass (matrixPhaseOperation phase slot) = slotClass slot := by
  unfold matrixPhaseOperation slotClass
  split_ifs <;> rfl

private theorem slot_class_zero (slot : Fin 131) : slotClass slot = 0 ↔ slot.val = 0 := by
  unfold slotClass
  split_ifs <;> simp_all <;> omega
private theorem slot_class_one (slot : Fin 131) : slotClass slot = 1 ↔ slot.val = 1 := by
  unfold slotClass
  split_ifs <;> simp_all <;> omega
private theorem slot_class_two (slot : Fin 131) : slotClass slot = 2 ↔ slot.val = 2 := by
  unfold slotClass
  split_ifs <;> simp_all <;> omega
private theorem slot_class_wait (slot : Fin 131) : slotClass slot = 3 ↔ 3 ≤ slot.val := by
  unfold slotClass
  split_ifs <;> simp_all <;> omega

private theorem stage_tile_injective (p : Params) (stage : Fin 2) :
    Function.Injective (stageTile p stage) := by
  intro first last same
  have values := congrArg Fin.val same
  change 2*first.val+stage.val = 2*last.val+stage.val at values
  apply Fin.ext
  omega

/-- Distinct phase/slot pairs on one stage select distinct ACTUAL events.
The proof uses actual record constructors and source clock injectivity;
same-parity waits are never identified as the same source invocation. -/
theorem matrix_phase_slot_ids_injective
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (stage : Fin 2) :
    Function.Injective (fun key : Fin (stageTileCount p stage) × Fin 131 =>
      matrixPhaseSlotId p profile initial a b pre stage key.1 key.2) := by
  rintro ⟨firstPhase,firstSlot⟩ ⟨lastPhase,lastSlot⟩ same
  have firstHere := matrix_phase_slot_record p profile initial a b pre w stage firstPhase firstSlot
  have lastHere := matrix_phase_slot_record p profile initial a b pre w stage lastPhase lastSlot
  change matrixPhaseSlotId p profile initial a b pre stage firstPhase firstSlot =
    matrixPhaseSlotId p profile initial a b pre stage lastPhase lastSlot at same
  rw [same] at firstHere
  have records := Option.some.inj (firstHere.symm.trans lastHere)
  have operations := congrArg MBarrierRecord.operation records
  rw [matrix_phase_record_operation,matrix_phase_record_operation] at operations
  have classes := congrArg operationClass operations
  rw [phase_operation_class,phase_operation_class] at classes
  by_cases firstZero : firstSlot.val = 0
  · have lastZero : lastSlot.val = 0 := (slot_class_zero lastSlot).mp (by
      rw [←classes]
      exact (slot_class_zero firstSlot).mpr firstZero)
    have ids := same
    simp only [matrixPhaseSlotId,firstZero,lastZero,↓reduceIte] at ids
    have tiles := matrix_arrival_ids_injective p profile initial a b pre ids
    exact Prod.ext (stage_tile_injective p stage tiles) (Fin.ext (firstZero.trans lastZero.symm))
  · by_cases firstOne : firstSlot.val = 1
    · have lastOne : lastSlot.val = 1 := (slot_class_one lastSlot).mp (by
        rw [←classes]
        exact (slot_class_one firstSlot).mpr firstOne)
      have lastZero : lastSlot.val ≠ 0 := by omega
      have ids := same
      simp only [matrixPhaseSlotId,firstZero,firstOne,lastZero,lastOne,↓reduceIte] at ids
      have tiles := matrix_copy_ids_injective p profile initial a b pre 0 ids
      exact Prod.ext (stage_tile_injective p stage tiles) (Fin.ext (firstOne.trans lastOne.symm))
    · by_cases firstTwo : firstSlot.val = 2
      · have lastTwo : lastSlot.val = 2 := (slot_class_two lastSlot).mp (by
          rw [←classes]
          exact (slot_class_two firstSlot).mpr firstTwo)
        have lastZero : lastSlot.val ≠ 0 := by omega
        have lastOne : lastSlot.val ≠ 1 := by omega
        have ids := same
        simp only [matrixPhaseSlotId,firstZero,firstOne,firstTwo,lastZero,lastOne,lastTwo,↓reduceIte] at ids
        have tiles := matrix_copy_ids_injective p profile initial a b pre 1 ids
        exact Prod.ext (stage_tile_injective p stage tiles) (Fin.ext (firstTwo.trans lastTwo.symm))
      · have firstWait : 3 ≤ firstSlot.val := by omega
        have lastWait : 3 ≤ lastSlot.val := (slot_class_wait lastSlot).mp (by
          rw [←classes]
          exact (slot_class_wait firstSlot).mpr firstWait)
        have lastZero : lastSlot.val ≠ 0 := by omega
        have lastOne : lastSlot.val ≠ 1 := by omega
        have lastTwo : lastSlot.val ≠ 2 := by omega
        have ids := same
        simp only [matrixPhaseSlotId,firstZero,firstOne,firstTwo,lastZero,lastOne,lastTwo,↓reduceIte] at ids
        have actual := matrix_wait_ids_equal p profile initial a b pre _ _ _ _ ids
        have lanes := congrArg (fun thread : ThreadCoord (geometry p) => thread.localThread.x.val) actual.1
        change firstSlot.val-3 = lastSlot.val-3 at lanes
        have slotsEqual : firstSlot = lastSlot := Fin.ext (by omega)
        exact Prod.ext (stage_tile_injective p stage actual.2) slotsEqual

#print axioms matrix_phase_slot_ids_injective
end HopperMatmulParam.Witness
