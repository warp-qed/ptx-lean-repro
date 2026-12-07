import Kernels.HopperMatmulParam.SourceCtaInventoryProof
import Kernels.HopperMatmulParam.WitnessObservedExecutionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- Concrete source-ordinal full-CTA matching for the named matrix candidate.
RF/co/sc remain those of the relation object supplied by later assembly. -/
noncomputable def matrixCtaInventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (relations : ConsistencyWitness) :
    ExecutionGraph.FullCTASourceInventory
      (relations.graph (matrixObserved p profile initial a b pre)) (geometry p)
        (1+p.slices.toNat) :=
  Classical.choice (source_cta_inventory p profile initial a b pre
    (matrixObserved p profile initial a b pre) relations
      (matrix_observed_complete p profile initial a b pre))

noncomputable def matrixCtaMatching
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (relations : ConsistencyWitness) : BarrierMatching :=
  (matrixCtaInventory p profile initial a b pre relations).matching

theorem matrix_cta_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (relations : ConsistencyWitness) :
    (relations.graph (matrixObserved p profile initial a b pre)).FullCTABarrierRules
      (geometry p) (matrixCtaMatching p profile initial a b pre relations) :=
  (matrixCtaInventory p profile initial a b pre relations).fullCTA
    (graph_source_unique_program_points p profile initial a b pre
      (matrixObserved p profile initial a b pre)
        (matrix_observed_complete p profile initial a b pre) relations)

#print axioms matrix_cta_protocol
end HopperMatmulParam.Witness
