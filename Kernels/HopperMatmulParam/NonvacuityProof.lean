import Kernels.HopperMatmulParam.WitnessFullMemoryProof
namespace HopperMatmulParam
open PTX.Model

/-- For EVERY original legal launch and matrix input, one SAME actual full
source execution is both Consistent and Complete under the public model. -/
theorem joint_nonvacuity
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete :=
  ⟨Witness.matrixObserved p profile initial a b pre,
    Witness.matrix_observed_consistent p profile initial a b pre,
    Witness.matrix_observed_complete p profile initial a b pre⟩

#print axioms joint_nonvacuity
end HopperMatmulParam
