import Kernels.HopperMatmulParam.WitnessMemoryCausalLawsProof
import Kernels.HopperMatmulParam.WitnessJointAssemblyProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
  (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
local notation "g" => ConsistencyWitness.graph (matrixMemoryWitness p profile initial a b pre) (matrixObserved p profile initial a b pre)
local notation "cause" => ConsistencyWitness.cause (matrixMemoryWitness p profile initial a b pre) (matrixObserved p profile initial a b pre)

/-- Exact remaining ORIGINAL obligations. This conditional assembly is
not a proof of either obligation or of nonvacuity. -/
theorem matrix_memory_laws_of_values_and_races
    (values : (g).toByteGraph.ValueAgreement (g).po cause)
    (races : (g).toByteGraph.CoherenceRaceFreedom (g).po cause) :
    (g).toByteGraph.EnabledMemoryLaws (g).po cause := by
  exact {
    sources := matrix_memory_read_source_law p profile initial a b pre
    values := values
    coherenceStructure := matrix_memory_coherence_structure p profile initial a b pre
    coherenceComparability := matrix_memory_coherence_comparable p profile initial a b pre
    coherenceRaces := races
    coherence := matrix_memory_coherence p profile initial a b pre
    singleCopy := matrix_memory_single_copy p profile initial a b pre
    rmw := matrix_memory_rmw_atomicity p profile initial a b pre
    scPerLocation := matrix_memory_sc_per_location p profile initial a b pre
    readBeforeWrite := matrix_memory_read_before_write p profile initial a b pre
    writeBeforeRead := matrix_memory_write_before_read p profile initial a b pre }

/-- Every original component is assembled on the concrete RF/co witness;
only values and co-race compatibility remain explicit. -/
theorem matrix_constraints_of_values_and_races
    (values : (g).toByteGraph.ValueAgreement (g).po cause)
    (races : (g).toByteGraph.CoherenceRaceFreedom (g).po cause) :
    CandidateConstraints (matrixObserved p profile initial a b pre) (matrixMemoryWitness p profile initial a b pre) := by
  apply matrix_candidate_constraints_of_remaining p profile initial a b pre
    (matrixRF p profile initial a b pre) (matrixCO p profile initial a b pre)
  · exact matrix_memory_rf_endpoints p profile initial a b pre
  · exact matrix_memory_co_endpoints p profile initial a b pre
  · intro noMixed
    exact matrix_memory_laws_of_values_and_races p profile initial a b pre values races
end
#print axioms matrix_memory_laws_of_values_and_races
#print axioms matrix_constraints_of_values_and_races
end HopperMatmulParam.Witness
