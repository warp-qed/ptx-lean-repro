import Common.Proof.Correspondence.UniformRaceCoherenceCorrespondence
import Kernels.TwoThreadAdd.RaceCorrespondence

namespace TwoThreadAdd.Unified.CoherenceCorrespondence
open PTX.Model
open TwoThreadAdd.Unified.RaceCorrespondence

/-- Both applicability and the tensor-map shape boundary follow from the
ORIGINAL completed program. No Pre strengthening,correctOracle or externally
supplied noMixed/untainted requirement. All chosen relations remain the same. -/
theorem complete_operation_read_value_coherence
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (execution : ObservedExecution (kernel p profile initial))
    (complete : execution.execution.Complete) (witness : ConsistencyWitness)
    (accepted : CandidateConstraints execution witness) :
    (witness.graph execution).toByteGraph.OperationReadSourceSpecification
      (witness.graph execution).po (witness.cause execution) ∧
    (witness.graph execution).toByteGraph.OperationValueAgreementSpecification
      (witness.graph execution).po (witness.cause execution) ∧
    (witness.graph execution).toByteGraph.OperationCoherenceRaceSpecification
      (witness.graph execution).po (witness.cause execution) := by
  apply accepted.operation_read_value_coherence
  · apply ExecutionGraph.uniform_conflicts_avoid_tensormap_of_generic
    exact complete_graph_generic p profile initial execution complete witness.rf witness.co witness.sc
  · exact complete_no_mixed_size_race p profile initial execution complete
      witness.rf witness.co witness.sc witness.barriers witness.mbarriers

#print axioms complete_operation_read_value_coherence
end TwoThreadAdd.Unified.CoherenceCorrespondence
