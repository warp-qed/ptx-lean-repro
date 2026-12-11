import Common.Proof.Correspondence.OrdinaryAcquireReleaseCorrespondence
import Common.Proof.Correspondence.ObservationFacetSpecification
import Common.Proof.Execution.Memory.GraphMemoryWidthRules
import Common.Proof.Composition.SequentialSnapshotEvidenceRules
import Common.PTX.MemoryModel.Consistency

namespace PTX.Model

/-- The common graph's memory shape is derived from actual interpreted
events, for a single launch or every actual snapshot of a shared history.
It is not an extra Kernel Pre or a new candidate consistency field. -/
theorem ExecutionContext.memory_wellFormed (context : ExecutionContext) (witness : ConsistencyWitness) :
    ∀ id memory, (witness.graph context).memory? id = some memory → memory.wellFormed := by
  cases context with
  | single observed =>
      intro id memory found
      exact (observed.graph_memory_ready witness.rf witness.co witness.sc id memory found).1
  | stream trace plan =>
      intro id memory found
      obtain ⟨event, actual, selected⟩ :=
        (OrdinaryAcquireReleaseSpecification.memory_view _ id memory).mp found
      have property := plan.graph_event_property trace witness.rf witness.co witness.sc
        (fun event => ∀ memory, event.memory? = some memory → memory.wellFormed)
        (by
          intro snapshot member localId localEvent localFound operation selected
          have localMemory : (snapshot.observed.toGraph witness.rf witness.co witness.sc).memory? localId =
              some operation := by
            change ((IndependentWriterWitness.baseGraph snapshot.observed).event? localId).bind Event.memory? =
              some operation
            rw [localFound]
            exact selected
          exact (snapshot.observed.graph_memory_ready witness.rf witness.co witness.sc localId operation localMemory).1)
        id event actual
      exact property memory selected

/-- Ordinary acquire/release synchronization is inserted into the existing
base closure. For streams the same graph, relations and actual API edges
are retained; byte/proxy cause itself is not transitively closed. -/
theorem ConsistencyWitness.ordinary_sw_into_base (witness : ConsistencyWitness)
    (context : ExecutionContext) (first last : Nat)
    (synchronized : (witness.graph context).acquireReleaseSW first last) :
    witness.base context first last := by
  have ordinary := (witness.graph context).sw_into_ordinary_base witness.barriers
    (Or.inr (Or.inr (Or.inl synchronized)))
  have copies := (witness.graph context).ordinary_base_subset_copy_aware_base
    witness.barriers witness.mbarriers ordinary
  have matrices := (witness.graph context).copy_aware_base_subset_wgmma_base
    witness.barriers witness.mbarriers copies
  cases context with
  | single observed => exact matrices
  | stream trace plan => exact Rel.TC.edge (Or.inl matrices)

/-- No program-family or descriptor-read-only restriction: event shape is
derived for this actual context, including streams and descriptor updates. -/
theorem ConsistencyWitness.ordinary_sync_correspondence (witness : ConsistencyWitness)
    (context : ExecutionContext) (first last : Nat) :
    ((witness.graph context).acquireReleaseSW first last ↔
      OrdinaryAcquireReleaseSpecification.Synchronizes (witness.graph context) first last) ∧
    (OrdinaryAcquireReleaseSpecification.Synchronizes (witness.graph context) first last →
      witness.base context first last) := by
  have comparison := OrdinaryAcquireReleaseSpecification.synchronizes_iff (witness.graph context)
    (context.memory_wellFormed witness) first last
  exact ⟨comparison, fun synchronized => witness.ordinary_sw_into_base context first last
    (comparison.mpr synchronized)⟩

/-- The final unified predicate supplies one witness for all comparisons
and the base-order consequence. None of its22 fields is removed or replaced. -/
theorem Consistent.ordinary_sync_correspondence (context : ExecutionContext) (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      ∀ first last,
        ((witness.graph context).acquireReleaseSW first last ↔
          OrdinaryAcquireReleaseSpecification.Synchronizes (witness.graph context) first last) ∧
        (OrdinaryAcquireReleaseSpecification.Synchronizes (witness.graph context) first last →
          witness.base context first last) := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  exact ⟨witness, checks, witness.ordinary_sync_correspondence context⟩

/-- Combine the independently stated pattern clauses with the already
typed RF/read-facet/RMW/write-facet path. Ordinary po is not a forwarding
edge, and a plain read cannot impersonate an intermediate atomic RMW. -/
def OrdinaryAcquireReleaseSpecification.FacetSynchronizes
    (graph : ExecutionGraph SymbolicByte) (first last : Nat) : Prop :=
  ∃ write read,
    OrdinaryAcquireReleaseSpecification.ReleasePattern graph first write ∧
    OrdinaryAcquireReleaseSpecification.AcquirePattern graph read last ∧
    graph.toByteGraph.FacetObservation graph.po write read ∧ graph.strong first last

theorem CandidateConstraints.ordinary_facet_sync_correspondence (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) (first last : Nat) :
    ((witness.graph context).acquireReleaseSW first last ↔
      OrdinaryAcquireReleaseSpecification.FacetSynchronizes (witness.graph context) first last) ∧
    (OrdinaryAcquireReleaseSpecification.FacetSynchronizes (witness.graph context) first last →
      witness.base context first last) := by
  have comparison := witness.ordinary_sync_correspondence context first last
  have replacement :
      OrdinaryAcquireReleaseSpecification.Synchronizes (witness.graph context) first last ↔
      OrdinaryAcquireReleaseSpecification.FacetSynchronizes (witness.graph context) first last := by
    simp only [OrdinaryAcquireReleaseSpecification.Synchronizes,
      OrdinaryAcquireReleaseSpecification.FacetSynchronizes,
      (witness.graph context).toByteGraph.observation_iff_facet_path
        (witness.graph context).po checks.readsFromEndpoints]
  exact ⟨comparison.1.trans replacement, fun path => comparison.2 (replacement.mpr path)⟩

theorem Consistent.ordinary_facet_sync_correspondence (context : ExecutionContext)
    (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      ∀ first last,
        ((witness.graph context).acquireReleaseSW first last ↔
          OrdinaryAcquireReleaseSpecification.FacetSynchronizes (witness.graph context) first last) ∧
        (OrdinaryAcquireReleaseSpecification.FacetSynchronizes (witness.graph context) first last →
          witness.base context first last) := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  exact ⟨witness, checks, checks.ordinary_facet_sync_correspondence context witness⟩

#print axioms ExecutionContext.memory_wellFormed
#print axioms ConsistencyWitness.ordinary_sw_into_base
#print axioms ConsistencyWitness.ordinary_sync_correspondence
#print axioms Consistent.ordinary_sync_correspondence
#print axioms CandidateConstraints.ordinary_facet_sync_correspondence
#print axioms Consistent.ordinary_facet_sync_correspondence
end PTX.Model
