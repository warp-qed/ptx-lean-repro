import Kernels.HopperMatmulParam.ObservationDomainProof
import Kernels.HopperMatmulParam.WitnessMatrixExecutionProof
namespace HopperMatmulParam.Witness
open PTX.Model
noncomputable def matrixObserved
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    ObservedExecution (kernel p profile initial) := by
  classical
  exact ⟨matrixExecution p profile initial a b pre,observationDomain p initial a b pre,
    fun byte=>if output : byte.allocation=2 ∧ byte.offset<2048 then
      matrixByte .f32 false 64 8 (product p a b) ⟨byte.offset,output.2⟩ else initial byte⟩

theorem matrix_observed_complete
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    (matrixObserved p profile initial a b pre).execution.Complete :=
  matrix_execution_complete p profile initial a b pre

#print axioms matrix_observed_complete
end HopperMatmulParam.Witness
