import Kernels.HopperMatmulParam.WitnessMemoryOutputValueProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- All actual read classes, on the unchanged SAME concrete candidate/RF/co.
No value, taint, applicability or correct-Oracle premise is supplied. -/
theorem matrix_memory_values
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ((matrixMemoryWitness p profile initial a b pre).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.ValueAgreement
      ((matrixMemoryWitness p profile initial a b pre).graph (matrixObserved p profile initial a b pre)).po
      ((matrixMemoryWitness p profile initial a b pre).cause (matrixObserved p profile initial a b pre)) := by
  intro read byte source value reading untainted readsFrom
  by_cases output : byte.allocation=2
  · exact matrix_memory_output_value p profile initial a b pre read byte source value reading output readsFrom
  · by_cases shared : byte.allocation=6
    · exact matrix_memory_shared_value p profile initial a b pre read byte source value reading shared readsFrom
    · exact matrix_memory_input_value p profile initial a b pre read byte source value reading output shared readsFrom

/-- Every ORIGINAL public candidate constraint, with the concrete relations
and real source protocols. This is the full common predicate, not a component
acceptance test, a special memory model, or an additional kernel Pre field. -/
theorem matrix_constraints
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    CandidateConstraints (matrixObserved p profile initial a b pre) (matrixMemoryWitness p profile initial a b pre) :=
  matrix_constraints_of_values p profile initial a b pre (matrix_memory_values p profile initial a b pre)

theorem matrix_observed_consistent
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    Consistent (matrixObserved p profile initial a b pre) :=
  ⟨kernel_admitted p profile initial,matrixMemoryWitness p profile initial a b pre,
    matrix_constraints p profile initial a b pre⟩

#print axioms matrix_memory_values
#print axioms matrix_constraints
#print axioms matrix_observed_consistent
end HopperMatmulParam.Witness
