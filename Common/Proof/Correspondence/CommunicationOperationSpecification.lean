import Common.Proof.Relations.RMWCommunicationRules
import Common.Proof.Correspondence.SCPerLocationAxiomSpecification

namespace PTX.Model.ByteGraph
variable {Byte : Type}

/-- Table20 excludes red from READ operations. Its internal data read
remains in the runtime RMW record and is not deleted. -/
def ISATable20ReadOperation (graph : ByteGraph Byte) (id : Nat) : Prop :=
  ∃ operation,graph.operation id=some operation ∧ operation.kind ≠ .reduction

/-- Typed §8.9.7 clauses after applying Table20's external read class.
The strong/overlap restriction is supplied where SC uses this relation. -/
def ISATable20Communication (graph : ByteGraph Byte) (first last : Nat) : Prop :=
  (graph.ISATable20ReadOperation last ∧
    graph.ISATypedFacetCommunication ⟨first,.write⟩ ⟨last,.read⟩) ∨
  graph.ISATypedFacetCommunication ⟨first,.write⟩ ⟨last,.write⟩ ∨
  (first ≠ last ∧ graph.ISATable20ReadOperation first ∧
    graph.ISATypedFacetCommunication ⟨first,.read⟩ ⟨last,.write⟩)

/-- For morally-strong pairs,red's internal RF/FR edges add no visibility
edge beyond co. This depends on the EXISTING atomicity/comparability/SC
laws;it is not an unconditional relabeling of an internal read as Table20
READ,and it is not a new constraint on candidate execution. -/
theorem strong_communication_iff_table20 (graph : ByteGraph Byte)
    (po : Rel Nat)
    (wellFormed : ∀ id operation,graph.operation id=some operation → operation.wellFormed)
    (readSources : ∀ byte source read,graph.rf byte source read →
      graph.readsByte read byte ∧ graph.sourceExists byte source)
    (coSources : ∀ byte source target,graph.co byte source target →
      graph.sourceExists byte source ∧ graph.sourceExists byte target)
    (comparable : graph.CoherenceComparability po)
    (atomicity : graph.RMWAtomicity po) (sc : graph.SCPerLocation po)
    (first last : Nat) (strong : graph.strong po first last) :
    graph.communication first last ↔ graph.ISATable20Communication first last := by
  classical
  constructor
  · rintro ⟨byte,chosen | ordered | ⟨different,source,chosen,ordered⟩⟩
    · have endpoints := readSources byte (.event first) last chosen
      obtain ⟨_,operation,found,access,reading,_⟩ := endpoints.1
      by_cases reduction : operation.kind=.reduction
      · have checked := wellFormed last operation found
        rw [MemoryOperation.wellFormed,reduction] at checked
        have atomic : graph.rmw last := ⟨operation,found,checked.2.1⟩
        have writing := graph.rmw_read_has_write last byte atomic endpoints.1
        have different : first ≠ last := by
          intro same
          subst first
          exact graph.rmw_cannot_read_own_write po sc last strong byte chosen
        have coherence := graph.reads_from_into_rmw_implies_co po comparable sc
          first last byte different strong endpoints.2 writing chosen
        exact Or.inr (Or.inl (.writeWrite byte first last endpoints.2 writing coherence))
      · exact Or.inl ⟨⟨operation,found,reduction⟩,
          .writeRead byte first last endpoints.2 endpoints.1 chosen⟩
    · have endpoints := coSources byte (.event first) (.event last) ordered
      exact Or.inr (Or.inl (.writeWrite byte first last endpoints.1 endpoints.2 ordered))
    · have readEnds := readSources byte source first chosen
      have writeEnds := coSources byte source (.event last) ordered
      obtain ⟨_,operation,found,access,reading,_⟩ := readEnds.1
      by_cases reduction : operation.kind=.reduction
      · have checked := wellFormed first operation found
        rw [MemoryOperation.wellFormed,reduction] at checked
        have atomic : graph.rmw first := ⟨operation,found,checked.2.1⟩
        have writing := graph.rmw_read_has_write first byte atomic readEnds.1
        have coherence := graph.from_read_out_of_rmw_implies_co po comparable atomicity
          first last byte different strong atomic writing writeEnds.2 ⟨source,chosen,ordered⟩
        exact Or.inr (Or.inl (.writeWrite byte first last writing writeEnds.2 coherence))
      · exact Or.inr (Or.inr ⟨different,⟨operation,found,reduction⟩,
          .readWrite byte first last source readEnds.1 writeEnds.2 readEnds.2 chosen ordered⟩)
  · intro communication
    apply (graph.communication_iff_typed_facet_projection readSources coSources first last).mpr
    rcases communication with ⟨_,read⟩ | write | ⟨different,_,readWrite⟩
    · exact Or.inl read
    · exact Or.inr (Or.inl write)
    · exact Or.inr (Or.inr ⟨different,readWrite⟩)

#print axioms strong_communication_iff_table20
end PTX.Model.ByteGraph

namespace PTX.Model

/-- The SAME accepted graph provides typing and actual interpreter legality.
The typed facet projection itself needs no mixed-size assumption. -/
theorem CandidateConstraints.communication_facet_correspondence
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness) (first last : Nat) :
    ((witness.graph execution).toByteGraph.communication first last ↔
      (witness.graph execution).toByteGraph.ISAProjectedCommunication first last) ∧
    (((witness.graph execution).toByteGraph.facetCommunication first last ∧
      ¬(witness.graph execution).toByteGraph.communication first last) →
      first=last ∧ ((witness.graph execution).toByteGraph.rmw first ∨
        ∃ operation,(witness.graph execution).toByteGraph.operation first=some operation ∧
          operation.kind=.tensorMapReplace)) := by
  constructor
  · exact (witness.graph execution).toByteGraph.communication_iff_typed_facet_projection
      accepted.readsFromEndpoints accepted.coherenceEndpoints first last
  · rintro ⟨facet,absent⟩
    apply (witness.graph execution).toByteGraph.communication_projection_omits_only_internal_read_write
      (fun id operation found => (execution.graph_memory_ready witness.rf witness.co witness.sc id operation found).1)
      accepted.readsFromEndpoints accepted.coherenceEndpoints first last facet absent

/-- Table20 excludes red's internal read at morally-strong communication
uses only under the original memory-law guard,not on arbitrary raw graphs. -/
theorem CandidateConstraints.table20_communication_correspondence
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness)
    (applicable : (witness.graph execution).toByteGraph.noMixedSizeRace
      (witness.graph execution).po (witness.cause execution))
    (first last : Nat)
    (strong : (witness.graph execution).toByteGraph.strong (witness.graph execution).po first last) :
    (witness.graph execution).toByteGraph.communication first last ↔
      (witness.graph execution).toByteGraph.ISATable20Communication first last := by
  have laws := accepted.enabled_memory_laws applicable
  exact (witness.graph execution).toByteGraph.strong_communication_iff_table20
    (witness.graph execution).po
    (fun id operation found => (execution.graph_memory_ready witness.rf witness.co witness.sc id operation found).1)
    accepted.readsFromEndpoints accepted.coherenceEndpoints
    laws.coherenceComparability laws.rmw laws.scPerLocation first last strong

theorem Consistent.communication_correspondence
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} (consistent : Consistent execution) :
    ∃ witness : ConsistencyWitness,CandidateConstraints execution witness ∧
      (∀ first last,
        ((witness.graph execution).toByteGraph.communication first last ↔
          (witness.graph execution).toByteGraph.ISAProjectedCommunication first last)) ∧
      ((witness.graph execution).toByteGraph.noMixedSizeRace
        (witness.graph execution).po (witness.cause execution) →
        ∀ first last,(witness.graph execution).toByteGraph.strong (witness.graph execution).po first last →
          ((witness.graph execution).toByteGraph.communication first last ↔
            (witness.graph execution).toByteGraph.ISATable20Communication first last)) := by
  obtain ⟨witness,accepted⟩ := consistent.witness
  exact ⟨witness,accepted,
    fun first last => (accepted.communication_facet_correspondence first last).1,
    fun applicable first last strong =>
      accepted.table20_communication_correspondence applicable first last strong⟩

#print axioms CandidateConstraints.communication_facet_correspondence
#print axioms CandidateConstraints.table20_communication_correspondence
#print axioms Consistent.communication_correspondence
end PTX.Model
