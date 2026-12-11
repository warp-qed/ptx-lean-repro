import Common.Proof.Correspondence.AddressIndexedCausalitySpecification
import Common.Proof.Correspondence.OperationCausalitySpecification
import Common.Proof.Correspondence.OrdinaryAcquireReleaseContextRules
import Common.Proof.Relations.GraphProxyEventRules

namespace PTX.Model

/-- Proxy-fence provenance comes from actual interpreted events, including
all snapshots of a stream. No extra Kernel Pre or local Consistent premise. -/
theorem ExecutionContext.proxyFenceEventsValid (context : ExecutionContext)
    (witness : ConsistencyWitness) :
    MachineState.ProxyFenceEventsValid (witness.graph context).events := by
  cases context with
  | single observed => exact observed.events_proxy_fence_validity
  | stream trace plan =>
      intro event fence member selected
      obtain ⟨id, found⟩ := List.mem_iff_getElem?.mp member
      have property := plan.graph_event_property trace witness.rf witness.co witness.sc
        (fun event => ∀ fence, event.rawProxyFence? = some fence →
          ∃ point, event.origin = .program point ∧ fence.supportedFor point.thread)
        (by
          intro snapshot member localId localEvent localFound localFence localSelected
          exact snapshot.observed.events_proxy_fence_validity localEvent localFence
            (List.mem_of_getElem? localFound) localSelected)
        id event found
      exact property fence selected

/-- The unified base is transitively closed; this says nothing about
transitivity of byte/proxy causality. -/
theorem ConsistencyWitness.base_transitive (witness : ConsistencyWitness)
    (context : ExecutionContext) : Rel.Transitive (witness.base context) := by
  cases context <;> intro a b c first second <;> exact Rel.tc_trans first second

/-- Normalize both actual contexts without dropping stream API/cut edges. -/
theorem ConsistencyWitness.cause_for_base_sync (witness : ConsistencyWitness)
    (context : ExecutionContext) :
    witness.cause context = (witness.graph context).wgmmaCauseForBaseAndSync
      witness.mbarriers (witness.base context) (witness.synchronization context) := by
  cases context <;> rfl

namespace ExecutionGraph

theorem preserved_iff_address_indexed (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation, graph.memory? id = some operation → operation.wellFormed)
    (matching : MBarrierMatching) (base synchronization : Rel Nat)
    (transitive : Rel.Transitive base) (byte : PhysicalByte) (first last : Nat) :
    graph.wgmmaProxyPreservedForBaseAndSync matching base synchronization byte first last ↔
      graph.AddressIndexedPreservedForBaseAndSyncSpecification matching base synchronization byte first last := by
  rw [graph.preserved_for_base_sync_iff_operation_route valid wellFormed matching
    base synchronization transitive byte first last]
  constructor
  · rintro ⟨source, target, sourceAccess, targetAccess, path⟩
    exact ⟨source, target, sourceAccess.2, targetAccess.2, sourceAccess.1, targetAccess.1, path⟩
  · rintro ⟨source, target, sourceAccess, targetAccess, sourceMap, targetMap, path⟩
    exact ⟨source, target, ⟨sourceMap, sourceAccess⟩, ⟨targetMap, targetAccess⟩, path⟩

theorem cause_iff_address_indexed (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation, graph.memory? id = some operation → operation.wellFormed)
    (matching : MBarrierMatching) (base synchronization : Rel Nat)
    (transitive : Rel.Transitive base) (byte : PhysicalByte) (first last : Nat) :
    graph.wgmmaCauseForBaseAndSync matching base synchronization byte first last ↔
      graph.AddressIndexedCausalityForBaseAndSyncSpecification matching base synchronization byte first last := by
  simp only [wgmmaCauseForBaseAndSync, AddressIndexedCausalityForBaseAndSyncSpecification,
    graph.preserved_iff_address_indexed valid wellFormed matching base synchronization transitive]

end ExecutionGraph

/-- SAME witness, SAME actual graph and SAME byte in either context.
The ten propagation branches retain their actual scope, range, alias,
completion and tensormap-exclusion guards. -/
theorem ConsistencyWitness.byte_cause_correspondence (witness : ConsistencyWitness)
    (context : ExecutionContext) (byte : PhysicalByte) (first last : Nat) :
    witness.cause context byte first last ↔
      (witness.graph context).AddressIndexedCausalityForBaseAndSyncSpecification witness.mbarriers
        (witness.base context) (witness.synchronization context) byte first last := by
  rw [witness.cause_for_base_sync context]
  exact (witness.graph context).cause_iff_address_indexed
    (context.proxyFenceEventsValid witness) (context.memory_wellFormed witness)
    witness.mbarriers (witness.base context) (witness.synchronization context)
    (witness.base_transitive context) byte first last

/-- Transport the entire original conditional memory record, including
its noMixedSizeRace guard and all eleven enabled fields. No selected law
is substituted for the record and no guard is assumed away. -/
theorem CandidateConstraints.address_indexed_context_memory (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    (witness.graph context).toByteGraph.MemoryAxioms (witness.graph context).po
      ((witness.graph context).AddressIndexedCausalityForBaseAndSyncSpecification
        witness.mbarriers (witness.base context) (witness.synchronization context)) := by
  have equality : witness.cause context =
      (witness.graph context).AddressIndexedCausalityForBaseAndSyncSpecification
        witness.mbarriers (witness.base context) (witness.synchronization context) := by
    funext byte first last
    exact propext (witness.byte_cause_correspondence context byte first last)
  rw [← equality]
  exact checks.memory

theorem Consistent.address_indexed_context_memory (context : ExecutionContext)
    (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      (witness.graph context).toByteGraph.MemoryAxioms (witness.graph context).po
        ((witness.graph context).AddressIndexedCausalityForBaseAndSyncSpecification
          witness.mbarriers (witness.base context) (witness.synchronization context)) := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  exact ⟨witness, checks, checks.address_indexed_context_memory context witness⟩

/-- Typed RF/write-facet/read-facet/RMW observation replaces the original
Observation only under the original SAME-candidate RF endpoint condition. -/
def ExecutionGraph.AddressIndexedFacetCausalitySpecification (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (base synchronization : Rel Nat)
    (byte : PhysicalByte) (first last : Nat) : Prop :=
  graph.AddressIndexedPreservedForBaseAndSyncSpecification matching base synchronization byte first last ∨
    ∃ middle, graph.toByteGraph.FacetObservation graph.po first middle ∧
      graph.AddressIndexedPreservedForBaseAndSyncSpecification matching base synchronization byte middle last

theorem CandidateConstraints.byte_facet_cause_correspondence (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness)
    (byte : PhysicalByte) (first last : Nat) :
    witness.cause context byte first last ↔
      (witness.graph context).AddressIndexedFacetCausalitySpecification witness.mbarriers
        (witness.base context) (witness.synchronization context) byte first last := by
  rw [witness.byte_cause_correspondence context byte first last]
  simp only [ExecutionGraph.AddressIndexedCausalityForBaseAndSyncSpecification,
    ExecutionGraph.AddressIndexedFacetCausalitySpecification,
    (witness.graph context).toByteGraph.observation_iff_facet_path
      (witness.graph context).po checks.readsFromEndpoints]

/-- This is a relation correspondence within the final unified predicate,
not a replacement acceptance predicate or a proof of all ISA primitives. -/
theorem Consistent.byte_facet_cause_correspondence (context : ExecutionContext)
    (consistent : Consistent context) :
    ∃ witness, CandidateConstraints context witness ∧
      ∀ byte first last, witness.cause context byte first last ↔
        (witness.graph context).AddressIndexedFacetCausalitySpecification witness.mbarriers
          (witness.base context) (witness.synchronization context) byte first last := by
  obtain ⟨witness, checks⟩ := consistent.context_witness
  exact ⟨witness, checks, checks.byte_facet_cause_correspondence context witness⟩

#print axioms ExecutionContext.proxyFenceEventsValid
#print axioms ConsistencyWitness.base_transitive
#print axioms ConsistencyWitness.cause_for_base_sync
#print axioms ExecutionGraph.preserved_iff_address_indexed
#print axioms ExecutionGraph.cause_iff_address_indexed
#print axioms ConsistencyWitness.byte_cause_correspondence
#print axioms CandidateConstraints.address_indexed_context_memory
#print axioms Consistent.address_indexed_context_memory
#print axioms CandidateConstraints.byte_facet_cause_correspondence
#print axioms Consistent.byte_facet_cause_correspondence
end PTX.Model
