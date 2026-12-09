import Common.Proof.Correspondence.UniformRaceCoherenceCorrespondence
import Kernels.SimpleMegakernel.Proof

namespace SimpleMegakernel.Unified.CoherenceCorrespondence
open PTX.Model

theorem complete_graph_generic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (execution : ObservedExecution (kernel p profile initial))
    (complete : execution.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (execution.toGraph rf co sc).memory? id=some operation) :
    operation.attributes.proxy=.generic := by
  rcases complete_event_memory_cases p profile initial execution complete rf co sc id operation found with
    ⟨thread,slot,value,same⟩ | ⟨thread,data,_,_,_,alternatives⟩ | ⟨site,_,same,_⟩
  · subst operation;rfl
  · rcases alternatives with ⟨same,_⟩ | ⟨access,_,same,_⟩ | ⟨access,_,same,_⟩
    all_goals subst operation;rfl
  · subst operation;rfl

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
end SimpleMegakernel.Unified.CoherenceCorrespondence
