import Kernels.HopperMatmulParam.WitnessCtaClockInventoryProof
import Kernels.HopperMatmulParam.SourcePrimitiveCausalityProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- A proof key, not an execution timestamp or additional model order.
The first coordinate counts ACTUAL completed local CTA invocations;
the second normalizes an event's clock by its next actual CTA invocation.
The remaining lexicographic coordinates distinguish program/async origin
and within-instruction phase, without assuming an artificial phase bound.
Normalizing by that endpoint makes equal tile waits from all 128 threads
have equal keys despite different producer/refill instruction counts. -/
abbrev MatrixClockKey := Nat × Int × Nat × Nat

def MatrixClockKey.Before (first last : MatrixClockKey) : Prop :=
  first.1 < last.1 ∨ first.1 = last.1 ∧
    (first.2.1 < last.2.1 ∨ first.2.1 = last.2.1 ∧
      (first.2.2.1 < last.2.2.1 ∨ first.2.2.1 = last.2.2.1 ∧ first.2.2.2 < last.2.2.2))

def MatrixClockKey.NotAfter (first last : MatrixClockKey) : Prop :=
  first.1 < last.1 ∨ first.1 = last.1 ∧
    (first.2.1 < last.2.1 ∨ first.2.1 = last.2.1 ∧
      (first.2.2.1 < last.2.2.1 ∨ first.2.2.1 = last.2.2.1 ∧ first.2.2.2 ≤ last.2.2.2))

theorem clock_key_before_transitive : Rel.Transitive MatrixClockKey.Before := by
  intro first middle last before after
  simp only [MatrixClockKey.Before] at *
  omega

theorem clock_key_before_irreflexive (key : MatrixClockKey) : ¬ key.Before key := by
  simp [MatrixClockKey.Before]

theorem clock_key_not_after_transitive : Rel.Transitive MatrixClockKey.NotAfter := by
  intro first middle last before after
  simp only [MatrixClockKey.NotAfter] at *
  omega

noncomputable def matrixOwnerCoord (p : Params) (owner : ThreadId) : ThreadCoord (geometry p) := by
  classical
  exact if found : ∃ thread : ThreadCoord (geometry p),(geometry p).threadId thread = owner then
    Classical.choose found else coord p 0

theorem matrix_owner_coord (p : Params) (thread : ThreadCoord (geometry p)) :
    matrixOwnerCoord p ((geometry p).threadId thread) = thread := by
  classical
  have found : ∃ actual : ThreadCoord (geometry p),(geometry p).threadId actual = (geometry p).threadId thread :=
    ⟨thread,rfl⟩
  simp only [matrixOwnerCoord,dif_pos found]
  exact (geometry p).threadId_injective (Classical.choose_spec found)

def instructionEpoch (clocks : List Nat) (instruction : Nat) (afterArrival : Bool) : Nat :=
  (clocks.filter (fun clock => decide (clock < instruction + if afterArrival then 1 else 0))).length

noncomputable def matrixSourceClockKey
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (instruction phase : Nat) (asynchronous : Bool) : MatrixClockKey :=
  let clocks := matrixCtaClocks p profile initial a b pre thread
  let epoch := instructionEpoch clocks instruction (!asynchronous && decide (0 < phase))
  (epoch,(instruction : Int)-((clocks[epoch]?.getD 0 : Nat) : Int),
    if asynchronous then 1 else 0,phase)

noncomputable def matrixOriginClockKey
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (origin : EventOrigin) : MatrixClockKey :=
  match origin with
  | .program point =>
      matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p point.thread)
        point.instruction point.phase false
  | .asynchronous owner instruction _ _ =>
      matrixSourceClockKey p profile initial a b pre (matrixOwnerCoord p owner) instruction 0 true
  | .boundary _ => (p.slices.toNat+2,0,0,0)
  | .observer _ _ => (p.slices.toNat+3,0,0,0)

theorem instruction_epoch_mono (clocks : List Nat) (first last : Nat)
    (before : first ≤ last) (afterFirst afterLast : Bool)
    (targets : first+(if afterFirst then 1 else 0) ≤ last+(if afterLast then 1 else 0)) :
    instructionEpoch clocks first afterFirst ≤ instructionEpoch clocks last afterLast := by
  induction clocks with
  | nil => simp [instructionEpoch]
  | cons clock clocks ih =>
    simp only [instructionEpoch,List.filter_cons]
    by_cases earlier : clock < first+(if afterFirst then 1 else 0)
    · have later : clock < last+(if afterLast then 1 else 0) := by omega
      simpa [instructionEpoch,earlier,later] using ih
    · by_cases later : clock < last+(if afterLast then 1 else 0)
      · simpa [instructionEpoch,earlier,later] using Nat.le_trans ih (Nat.le_succ _)
      · simpa [instructionEpoch,earlier,later] using ih

noncomputable def matrixEventClockKey
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (event : Event SymbolicByte) : MatrixClockKey :=
  match event.origin,event.kind with
  | .boundary _,.boundary .kernelStart => (0,-100,0,0)
  | _,_ => matrixOriginClockKey p profile initial a b pre event.origin

theorem matrix_source_clock_key_program_order
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (first last firstPhase lastPhase : Nat)
    (before : first < last ∨ first = last ∧ firstPhase < lastPhase) :
    (matrixSourceClockKey p profile initial a b pre thread first firstPhase false).Before
      (matrixSourceClockKey p profile initial a b pre thread last lastPhase false) := by
  let clocks := matrixCtaClocks p profile initial a b pre thread
  let firstEpoch := instructionEpoch clocks first (decide (0 < firstPhase))
  let lastEpoch := instructionEpoch clocks last (decide (0 < lastPhase))
  have clockLe : first ≤ last := by rcases before with earlier | ⟨same,phase⟩ <;> omega
  have targets : first+(if decide (0 < firstPhase) then 1 else 0) ≤
      last+(if decide (0 < lastPhase) then 1 else 0) := by
    by_cases fp : 0 < firstPhase <;> by_cases lp : 0 < lastPhase <;>
      simp only [fp,lp,decide_true,decide_false,Bool.true_eq,Bool.false_eq_true,↓reduceIte] <;>
      rcases before with earlier | ⟨same,phase⟩ <;> omega
  have epochs : firstEpoch ≤ lastEpoch :=
    instruction_epoch_mono clocks first last clockLe _ _ targets
  change firstEpoch < lastEpoch ∨ firstEpoch = lastEpoch ∧
    ((first : Int)-((clocks[firstEpoch]?.getD 0 : Nat) : Int) <
        (last : Int)-((clocks[lastEpoch]?.getD 0 : Nat) : Int) ∨
      (first : Int)-((clocks[firstEpoch]?.getD 0 : Nat) : Int) =
        (last : Int)-((clocks[lastEpoch]?.getD 0 : Nat) : Int) ∧
        ((0 : Nat) < 0 ∨ (0 : Nat) = 0 ∧ firstPhase < lastPhase))
  rcases Nat.lt_or_eq_of_le epochs with earlier | same
  · exact Or.inl earlier
  · refine Or.inr ⟨same,?_⟩
    rw [same]
    rcases before with earlier | ⟨clockEq,phaseLt⟩ <;> omega

#print axioms matrix_source_clock_key_program_order
#print axioms clock_key_before_transitive
#print axioms matrix_owner_coord
#print axioms instruction_epoch_mono
end HopperMatmulParam.Witness
