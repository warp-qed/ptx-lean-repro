import Tests.Execution.TensorMapHistory.ReadPayloadProof
import Tests.Execution.TensorMapHistory.AssemblyProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- All eleven original guarded memory laws use the same actual byte graph,
source values, per-event layouts, rf/co and final (nontransitively closed)
causality. No race/taint guard, Kernel Pre or source instruction is changed. -/
theorem history_memory_axioms (profile : MachineProfile) (first second : BitVec 64) :
    (historyGraph profile first second).toByteGraph.MemoryAxioms
      (historyGraph profile first second).po
      ((historyWitness profile first second).cause (.stream (history profile first second) memoryPlan)) := by
  rw [history_byte_graph]
  exact ForwardSingleWriter.memory_axioms (baseGraph profile first second).toByteGraph
    (history_forward_writer_evidence profile first second) _ _
    (actual_po_forward (historyWitness profile first second) profile first second)
    (history_cause_forward profile first second)

/-- The original full CandidateConstraints structure, now unconditional for
this concrete history and its arbitrary two input words. No remaining memory
premise is hidden in this theorem. Source/stream admission is proved separately in ConsistencyProof. -/
theorem history_candidate_constraints (profile : MachineProfile) (first second : BitVec 64) :
    CandidateConstraints (.stream (history profile first second) memoryPlan)
      (historyWitness profile first second) :=
  history_constraints_of_memory profile first second (history_memory_axioms profile first second)

theorem history_component_consistent (profile : MachineProfile) (first second : BitVec 64) :
    ComponentConsistent (.stream (history profile first second) memoryPlan) :=
  ⟨historyWitness profile first second,history_candidate_constraints profile first second⟩

/-- Joint nonvacuity of the same complete common history and same full
component witness. This theorem states the component layer; ConsistencyProof additionally
connects actual source/resource/input admission and the universal TMA source
capability to establish full Consistent on this same history. -/
theorem history_joint_component_nonvacuity (profile : MachineProfile) (first second : BitVec 64) :
    ∃ e : ExecutionContext,e= .stream (history profile first second) memoryPlan ∧
      ComponentConsistent e ∧ e.Complete :=
  ⟨.stream (history profile first second) memoryPlan,rfl,
    history_component_consistent profile first second,history_complete profile first second⟩

#print axioms history_memory_axioms
#print axioms history_candidate_constraints
#print axioms history_joint_component_nonvacuity
end PTX.Model.Tests.TensorMapHistory
