import Kernels.HopperMatmulParam.WitnessFullCauseKeyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
  (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
local notation "g" => ConsistencyWitness.graph (matrixMemoryWitness p profile initial a b pre) (matrixObserved p profile initial a b pre)
local notation "cause" => ConsistencyWitness.cause (matrixMemoryWitness p profile initial a b pre) (matrixObserved p profile initial a b pre)

/-- Actual overlapping writes ordered by full COMMON cause respect the
concrete co relation. -/
theorem matrix_memory_coherence :
    (g).toByteGraph.CoherenceAxiom cause := by
  intro first last byte firstValue lastValue firstWrite lastWrite causal
  exact ⟨⟨firstValue,firstWrite⟩,⟨lastValue,lastWrite⟩,
    matrix_memory_cause_clock_key p profile initial a b pre byte first last causal⟩

theorem matrix_memory_read_before_write :
    (g).toByteGraph.CausalityReadBeforeWrite cause := by
  intro read write byte actualRead actualWrite causal readsFrom
  have forward := matrix_memory_cause_clock_key p profile initial a b pre byte read write causal
  have reverse := matrix_memory_rf_key_before p profile initial a b pre byte write read readsFrom
  exact clock_key_before_irreflexive _ (clock_key_before_transitive forward reverse)

theorem matrix_memory_write_before_read :
    (g).toByteGraph.CausalityWriteBeforeRead cause := by
  intro write read byte source value actualWrite actualRead causal coherence readsFrom
  exact matrix_memory_no_earlier_source p profile initial a b pre byte write read source
    (matrix_memory_cause_clock_key p profile initial a b pre byte write read causal) coherence readsFrom
end
#print axioms matrix_memory_coherence
#print axioms matrix_memory_read_before_write
#print axioms matrix_memory_write_before_read
end HopperMatmulParam.Witness
