import Kernels.HopperMatmulParam.SourceThreadWgmmaSequenceProof
import Kernels.HopperMatmulParam.WitnessObservedExecutionProof
import Kernels.HopperMatmulParam.GraphSourceIdentityProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

noncomputable def matrixSourceInventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    SourceThreadInventory p profile initial (matrixObserved p profile initial a b pre) thread := by
  classical
  apply Classical.choice
  obtain ⟨snapshot,rest⟩ := complete_raw_execution p initial profile a b pre thread
    ((matrixObserved p profile initial a b pre).execution.oracle thread)
    ((matrixObserved p profile initial a b pre).execution.steps thread)
    (matrix_observed_complete p profile initial a b pre thread)
  exact graph_source_thread_inventory p profile initial a b pre
    (matrixObserved p profile initial a b pre) w (kernel_admitted p profile initial)
    (matrix_observed_complete p profile initial a b pre) thread snapshot

theorem matrix_wgmma_sequence_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    ∃ sequence : ExecutionGraph.WgmmaSourceSequence
      (w.graph (matrixObserved p profile initial a b pre)) ((geometry p).threadId thread) p.slices.toNat,
      ∀ i, ∃ counter clock,
        (counter,clock) ∈ (matrixSourceInventory p profile initial a b pre w thread).log ∧
        counter.toNat = i.val ∧ sequence.point i = sourceComputePoint p thread (counter,clock-3) := by
  exact source_thread_wgmma_sequence_of_program_points p profile initial a b pre
    (matrixObserved p profile initial a b pre) w
    (graph_source_unique_program_points p profile initial a b pre
      (matrixObserved p profile initial a b pre) (matrix_observed_complete p profile initial a b pre) w)
    (kernel_admitted p profile initial) (matrix_observed_complete p profile initial a b pre)
    thread (matrixSourceInventory p profile initial a b pre w thread)

noncomputable def matrixWgmmaSequence
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    ExecutionGraph.WgmmaSourceSequence
      (w.graph (matrixObserved p profile initial a b pre)) ((geometry p).threadId thread) p.slices.toNat :=
  Classical.choose (matrix_wgmma_sequence_exists p profile initial a b pre w thread)

theorem matrix_wgmma_sequence_meta
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) (i : Fin p.slices.toNat) :
    ∃ counter clock,
      (counter,clock) ∈ (matrixSourceInventory p profile initial a b pre w thread).log ∧
      counter.toNat = i.val ∧
      (matrixWgmmaSequence p profile initial a b pre w thread).point i =
        sourceComputePoint p thread (counter,clock-3) :=
  Classical.choose_spec (matrix_wgmma_sequence_exists p profile initial a b pre w thread) i

#print axioms matrix_wgmma_sequence_exists
end HopperMatmulParam.Witness
