import Kernels.HopperMatmulParam.WitnessPhaseSlotProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_phase_slot_get
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    (matrixStagePhaseIds p profile initial a b pre stage phase)[slot.val]? =
      some (matrixPhaseSlotId p profile initial a b pre stage phase slot) := by
  by_cases small : slot.val < 3
  · have cases : slot.val = 0 ∨ slot.val = 1 ∨ slot.val = 2 := by omega
    rcases cases with zero | one | two
    · have equal : slot = 0 := Fin.ext zero
      subst slot
      rfl
    · have equal : slot = 1 := Fin.ext one
      subst slot
      rfl
    · have equal : slot = 2 := Fin.ext two
      subst slot
      rfl
  · have zero : slot.val ≠ 0 := by omega
    have one : slot.val ≠ 1 := by omega
    have two : slot.val ≠ 2 := by omega
    have bound : slot.val-3 < (List.finRange 128).length := by
      simp only [List.length_finRange]
      have inside := slot.isLt
      omega
    simp only [matrixStagePhaseIds,List.getElem?_append,List.length_cons,List.length_nil]
    simp only [Nat.reduceAdd,small,↓reduceIte,List.getElem?_map]
    rw [List.getElem?_eq_getElem bound]
    simp only [List.getElem_finRange,Option.map_some,matrixPhaseSlotId,zero,one,two,↓reduceIte]
    apply congrArg (fun lane : Fin 128 => some
      (matrixWaitId p profile initial a b pre (coord p lane) (stageTile p stage phase)))
    exact Fin.ext rfl

private theorem phase_flatMap_get {α β : Type} (keys : List α) (block : α → List β)
    (length : ∀ key ∈ keys, (block key).length = 131)
    (i j : Nat) (inside : i < keys.length) (slot : j < 131) :
    (keys.flatMap block)[131*i+j]? = (block (keys[i]'inside))[j]? := by
  induction keys generalizing i with
  | nil => simp at inside
  | cons head tail ih =>
    have headLength := length head List.mem_cons_self
    have tailLength : ∀ key ∈ tail, (block key).length = 131 :=
      fun key member => length key (List.mem_cons_of_mem head member)
    cases i with
    | zero =>
      simp only [List.flatMap_cons,Nat.mul_zero,Nat.zero_add,List.getElem_cons_zero]
      rw [List.getElem?_append,headLength]
      simp only [slot,↓reduceIte]
    | succ i =>
      simp only [List.flatMap_cons,List.getElem_cons_succ]
      rw [List.getElem?_append,headLength]
      have notHead : ¬ 131*(i+1)+j < 131 := by omega
      simp only [notHead,↓reduceIte]
      have subtract : 131*(i+1)+j-131 = 131*i+j := by omega
      rw [subtract]
      exact ih tailLength i (by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using inside)

/-- Indexed access into the SAME append/flatMap history defined from real
event IDs. The table is not replaced by a different synthetic history. -/
theorem matrix_stage_history_phase_get
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (stage : Fin 2) (phase : Fin (stageTileCount p stage)) (slot : Fin 131) :
    (matrixStageHistory p profile initial a b pre stage)[1+131*phase.val+slot.val]? =
      some (matrixPhaseSlotId p profile initial a b pre stage phase slot) := by
  unfold matrixStageHistory
  rw [List.getElem?_append]
  simp only [List.length_singleton]
  have notInit : ¬ 1+131*phase.val+slot.val < 1 := by omega
  simp only [notInit,↓reduceIte]
  have subtract : 1+131*phase.val+slot.val-1 = 131*phase.val+slot.val := by omega
  rw [subtract]
  have flattened := phase_flatMap_get (List.finRange (stageTileCount p stage))
    (fun q => matrixStagePhaseIds p profile initial a b pre stage q)
    (fun q _ => matrix_stage_phase_length p profile initial a b pre stage q)
    phase.val slot.val (by simpa only [List.length_finRange] using phase.isLt) slot.isLt
  simp only [List.getElem_finRange] at flattened
  exact flattened.trans (matrix_phase_slot_get p profile initial a b pre stage phase slot)

#print axioms matrix_phase_slot_get
#print axioms matrix_stage_history_phase_get
end HopperMatmulParam.Witness
