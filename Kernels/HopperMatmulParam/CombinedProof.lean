import Kernels.HopperMatmulParam.UniversalCorrectnessProof
import Kernels.HopperMatmulParam.NonvacuityProof
namespace HopperMatmulParam
open PTX.Model

theorem correctness_and_nonvacuity
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    (∀ e : ObservedExecution (kernel p profile initial),Consistent e → e.execution.Complete → Post p a b e.observe) ∧
      (∃ e : ObservedExecution (kernel p profile initial),Consistent e ∧ e.execution.Complete) :=
  ⟨universal_correctness p profile initial a b pre,joint_nonvacuity p profile initial a b pre⟩

#print axioms universal_correctness
#print axioms joint_nonvacuity
#print axioms pre_satisfiable
#print axioms correctness_and_nonvacuity
end HopperMatmulParam
