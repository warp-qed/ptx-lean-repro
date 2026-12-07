import Kernels.HopperMatmulParam.WitnessWgmmaSequenceProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem matrix_wgmma_sequence_ids_identify_source
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (firstThread lastThread : ThreadCoord (geometry p))
    (first last : Fin p.slices.toNat)
    (same : (matrixWgmmaSequence p profile initial a b pre w firstThread).id first =
      (matrixWgmmaSequence p profile initial a b pre w lastThread).id last) :
    firstThread = lastThread ∧ first = last := by
  have left := (matrixWgmmaSequence p profile initial a b pre w firstThread).found first
  have right := (matrixWgmmaSequence p profile initial a b pre w lastThread).found last
  rw [same] at left
  have points := congrArg Prod.fst (Option.some.inj (left.symm.trans right))
  have owners := congrArg ProgramPoint.thread points
  rw [(matrixWgmmaSequence p profile initial a b pre w firstThread).owner,
    (matrixWgmmaSequence p profile initial a b pre w lastThread).owner] at owners
  have threads := (geometry p).threadId_injective owners
  subst lastThread
  exact ⟨rfl,(matrixWgmmaSequence p profile initial a b pre w firstThread).ordered.injective
    (congrArg ProgramPoint.instruction points)⟩

noncomputable def matrixWgmmaGeneration
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) : Nat := by
  classical
  exact if found : ∃ source : ThreadCoord (geometry p) × Fin p.slices.toNat,
      (matrixWgmmaSequence p profile initial a b pre w source.1).id source.2 = id then
    (Classical.choose found).2.val else 0

noncomputable def matrixWgmmaMatching
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) : WgmmaMatching :=
  ⟨matrixWgmmaGeneration p profile initial a b pre w⟩

theorem matrix_wgmma_generation_at
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (tile : Fin p.slices.toNat) :
    (matrixWgmmaMatching p profile initial a b pre w).generation
      ((matrixWgmmaSequence p profile initial a b pre w thread).id tile) = tile.val := by
  classical
  let id := (matrixWgmmaSequence p profile initial a b pre w thread).id tile
  have found : ∃ source : ThreadCoord (geometry p) × Fin p.slices.toNat,
      (matrixWgmmaSequence p profile initial a b pre w source.1).id source.2 = id :=
    ⟨(thread,tile),rfl⟩
  have chosen := Classical.choose_spec found
  have sourceEq := matrix_wgmma_sequence_ids_identify_source p profile initial a b pre w
    (Classical.choose found).1 thread (Classical.choose found).2 tile chosen
  change matrixWgmmaGeneration p profile initial a b pre w id = tile.val
  simp only [matrixWgmmaGeneration,dif_pos found]
  exact congrArg Fin.val sourceEq.2

#print axioms matrix_wgmma_generation_at
end HopperMatmulParam.Witness
