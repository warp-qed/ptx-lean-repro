import Kernels.HopperMatmulParam.WitnessMemoryAssemblyProof
import Kernels.HopperMatmulParam.WitnessMemoryCoherenceRaceProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
  (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
local notation "g" => ConsistencyWitness.graph (matrixMemoryWitness p profile initial a b pre) (matrixObserved p profile initial a b pre)
local notation "cause" => ConsistencyWitness.cause (matrixMemoryWitness p profile initial a b pre) (matrixObserved p profile initial a b pre)

/-- The remaining original obligation is exactly ValueAgreement on actual
reads and the concrete RF. It is not a new hypothesis of Pre or Consistent. -/
theorem matrix_memory_laws_of_values
    (values : (g).toByteGraph.ValueAgreement (g).po cause) :
    (g).toByteGraph.EnabledMemoryLaws (g).po cause :=
  matrix_memory_laws_of_values_and_races p profile initial a b pre values
    (matrix_memory_coherence_races p profile initial a b pre)

theorem matrix_constraints_of_values
    (values : (g).toByteGraph.ValueAgreement (g).po cause) :
    CandidateConstraints (matrixObserved p profile initial a b pre) (matrixMemoryWitness p profile initial a b pre) :=
  matrix_constraints_of_values_and_races p profile initial a b pre values
    (matrix_memory_coherence_races p profile initial a b pre)
end
#print axioms matrix_memory_laws_of_values
#print axioms matrix_constraints_of_values
end HopperMatmulParam.Witness
