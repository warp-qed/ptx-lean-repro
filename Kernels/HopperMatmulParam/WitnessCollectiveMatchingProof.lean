import Kernels.HopperMatmulParam.WitnessCollectiveFamilyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_collective_ids_identify_source
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (firstThread lastThread : ThreadCoord (geometry p))
    (first last : Fin p.slices.toNat) (firstSlot lastSlot : Fin 2)
    (same : matrixLoopCollectiveId p profile initial a b pre firstThread first firstSlot =
      matrixLoopCollectiveId p profile initial a b pre lastThread last lastSlot) :
    firstThread = lastThread ∧ first = last ∧ firstSlot = lastSlot := by
  have left := matrix_loop_collective_record p profile initial a b pre w firstThread first firstSlot
  have right := matrix_loop_collective_record p profile initial a b pre w lastThread last lastSlot
  rw [same] at left
  have equal := Option.some.inj (left.symm.trans right)
  have points := congrArg Prod.fst equal
  have records := congrArg Prod.snd equal
  have owners := congrArg ProgramPoint.thread points
  dsimp only at owners
  have threads := (geometry p).threadId_injective owners
  subst lastThread
  have pcs := congrArg WgmmaControlRecord.pc records
  dsimp only at pcs
  have slots : firstSlot = lastSlot := Fin.ext (by omega)
  subst lastSlot
  have clocks := congrArg ProgramPoint.instruction points
  dsimp only at clocks
  have clockEq : matrixCollectiveClock p profile initial a b pre firstThread first =
      matrixCollectiveClock p profile initial a b pre firstThread last := by omega
  exact ⟨rfl,(matrix_collective_clock_strictMono p profile initial a b pre firstThread).injective clockEq,rfl⟩

theorem matrix_entry_ne_loop_collective
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (firstThread lastThread : ThreadCoord (geometry p))
    (tile : Fin p.slices.toNat) (slot : Fin 2) :
    matrixEntryCollectiveId p profile initial a b pre firstThread ≠
      matrixLoopCollectiveId p profile initial a b pre lastThread tile slot := by
  intro same
  have left := matrix_entry_collective_record p profile initial a b pre w firstThread
  have right := matrix_loop_collective_record p profile initial a b pre w lastThread tile slot
  rw [same] at left
  have pcs := congrArg (fun value : ProgramPoint × WgmmaControlRecord => value.2.pc)
    (Option.some.inj (left.symm.trans right))
  dsimp only at pcs
  omega

noncomputable def matrixCollectiveGeneration
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) (id : Nat) : Nat := by
  classical
  exact if found : ∃ source : ThreadCoord (geometry p) × Fin p.slices.toNat × Fin 2,
      matrixLoopCollectiveId p profile initial a b pre source.1 source.2.1 source.2.2 = id then
    1+2*(Classical.choose found).2.1.val+(Classical.choose found).2.2.val else 0

noncomputable def matrixCollectiveMatching
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) : WgmmaControlMatching :=
  ⟨matrixCollectiveGeneration p profile initial a b pre⟩

theorem matrix_loop_collective_generation
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) (slot : Fin 2) :
    (matrixCollectiveMatching p profile initial a b pre).generation
      (matrixLoopCollectiveId p profile initial a b pre thread tile slot) = 1+2*tile.val+slot.val := by
  classical
  let id := matrixLoopCollectiveId p profile initial a b pre thread tile slot
  have found : ∃ source : ThreadCoord (geometry p) × Fin p.slices.toNat × Fin 2,
      matrixLoopCollectiveId p profile initial a b pre source.1 source.2.1 source.2.2 = id :=
    ⟨(thread,tile,slot),rfl⟩
  have chosen := Classical.choose_spec found
  have sourceEq := matrix_collective_ids_identify_source p profile initial a b pre w
    (Classical.choose found).1 thread (Classical.choose found).2.1 tile (Classical.choose found).2.2 slot chosen
  change matrixCollectiveGeneration p profile initial a b pre id = _
  simp only [matrixCollectiveGeneration,dif_pos found,sourceEq.2.1,sourceEq.2.2]

theorem matrix_entry_collective_generation
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    (matrixCollectiveMatching p profile initial a b pre).generation
      (matrixEntryCollectiveId p profile initial a b pre thread) = 0 := by
  classical
  have absent : ¬ ∃ source : ThreadCoord (geometry p) × Fin p.slices.toNat × Fin 2,
      matrixLoopCollectiveId p profile initial a b pre source.1 source.2.1 source.2.2 =
        matrixEntryCollectiveId p profile initial a b pre thread := by
    rintro ⟨source,same⟩
    exact matrix_entry_ne_loop_collective p profile initial a b pre w thread
      source.1 source.2.1 source.2.2 same.symm
  simp only [matrixCollectiveMatching,matrixCollectiveGeneration,dif_neg absent]

#print axioms matrix_loop_collective_generation
#print axioms matrix_entry_collective_generation
end HopperMatmulParam.Witness
