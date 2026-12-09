import Common.Proof.Correspondence.ObservationFacetSpecification

namespace PTX.Model
universe u
namespace ByteGraph
variable {Byte : Type u}

/-- Semantic data facets of the SAME physical byte. RMW internal reads,
including reduction reads,are retained. This is not Table20's instruction
READ/acquire classification and does not replace that separate guard. -/
inductive ByteFacetCommunication (graph : ByteGraph Byte) (byte : PhysicalByte) :
    Rel MemoryFacetVertex where
  | readsFrom (write read : Nat)
      (writing : ∃ value,graph.writes write byte value)
      (reading : graph.readsByte read byte)
      (chosen : graph.rf byte (.event write) read) :
      ByteFacetCommunication graph byte ⟨write,.write⟩ ⟨read,.read⟩
  | coherence (first last : Nat)
      (writingFirst : ∃ value,graph.writes first byte value)
      (writingLast : ∃ value,graph.writes last byte value)
      (ordered : graph.co byte (.event first) (.event last)) :
      ByteFacetCommunication graph byte ⟨first,.write⟩ ⟨last,.write⟩
  | fromRead (read write : Nat) (source : WriteSource)
      (reading : graph.readsByte read byte)
      (writing : ∃ value,graph.writes write byte value)
      (existing : graph.sourceExists byte source)
      (chosen : graph.rf byte source read)
      (ordered : graph.co byte source (.event write)) :
      ByteFacetCommunication graph byte ⟨read,.read⟩ ⟨write,.write⟩

/-- Coherence must compare causal writes even when morally weak. Merely
excluding backwards communication would not require any edge to exist. -/
def CausalWriteComparability (graph : ByteGraph Byte)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ byte first last firstValue lastValue,
    graph.writes first byte firstValue → graph.writes last byte lastValue →
    cause byte first last →
      graph.co byte (.event first) (.event last) ∨
        graph.co byte (.event last) (.event first)

/-- Each comparison uses its own physical byte,not a union over bytes.
The cause is the given integrated relation;no internal PO or extra
cross-proxy/control edges are invented by the facet representation. -/
def FacetCausalCompatibility (graph : ByteGraph Byte)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ byte first last,graph.ByteFacetCommunication byte first last →
    ¬cause byte last.operation first.operation

/-- PTX8.9.6/8.10.1 positive write ordering and8.10.6's two read/source
exclusions jointly match a per-byte facet-cycle presentation,including
morally weak pairs. This is relative to existing byte reads/RMW/cause
primitives;it is not a complete independent ISA or Alloy-model proof. -/
theorem causal_bundle_iff_facet_specification (graph : ByteGraph Byte)
    (cause : PhysicalByte → Rel Nat)
    (structureLaw : graph.CoherenceStructure)
    (coSources : ∀ byte source target,graph.co byte source target →
      graph.sourceExists byte source ∧ graph.sourceExists byte target) :
    (graph.CoherenceAxiom cause ∧ graph.CausalityReadBeforeWrite cause ∧
      graph.CausalityWriteBeforeRead cause) ↔
      graph.CausalWriteComparability cause ∧ graph.FacetCausalCompatibility cause := by
  constructor
  · rintro ⟨coherence,readBefore,writeBefore⟩
    constructor
    · intro byte first last firstValue lastValue firstWrite lastWrite ordered
      exact Or.inl (coherence first last byte firstValue lastValue firstWrite lastWrite ordered)
    · intro byte first last communication backwards
      cases communication with
      | readsFrom write read writing reading chosen =>
        exact readBefore read write byte reading writing backwards chosen
      | coherence first last firstWriting lastWriting ordered =>
        obtain ⟨firstValue,firstWrite⟩ := firstWriting
        obtain ⟨lastValue,lastWrite⟩ := lastWriting
        have opposite := coherence last first byte lastValue firstValue lastWrite firstWrite backwards
        exact structureLaw.1 byte (.event first)
          (structureLaw.2.1 byte ordered opposite)
      | fromRead read write source reading writing _ chosen ordered =>
        obtain ⟨value,written⟩ := writing
        exact writeBefore write read byte source value written reading backwards ordered chosen
  · rintro ⟨comparable,compatible⟩
    refine ⟨?_,?_,?_⟩
    · intro first last byte firstValue lastValue firstWrite lastWrite ordered
      rcases comparable byte first last firstValue lastValue firstWrite lastWrite ordered with
        forward | backward
      · exact forward
      · exact False.elim
          (compatible byte ⟨last,.write⟩ ⟨first,.write⟩
            (.coherence last first ⟨lastValue,lastWrite⟩ ⟨firstValue,firstWrite⟩ backward) ordered)
    · intro read write byte reading writing ordered chosen
      exact compatible byte ⟨write,.write⟩ ⟨read,.read⟩
        (.readsFrom write read writing reading chosen) ordered
    · intro write read byte source value writing reading ordered sourceBefore chosen
      exact compatible byte ⟨read,.read⟩ ⟨write,.write⟩
        (.fromRead read write source reading ⟨value,writing⟩
          (coSources byte source (.event write) sourceBefore).1 chosen sourceBefore) ordered

/-- At operation level only an RMW-internal FR can be omitted. RF/co
diagonal edges stay. Keep the byte parameter when comparing with cause. -/
def OperationByteCommunication (graph : ByteGraph Byte)
    (byte : PhysicalByte) (first last : Nat) : Prop :=
  graph.rf byte (.event first) last ∨ graph.co byte (.event first) (.event last) ∨
    (first ≠ last ∧ graph.fr byte first last)

def OperationCausalCompatibility (graph : ByteGraph Byte)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ byte first last,graph.OperationByteCommunication byte first last →
    ¬cause byte last first

/-- A writing operation cannot causally follow itself under the existing
positive coherence law and strict coherence order. No moral-strength or
SC-per-location premise is used. -/
theorem causal_write_self_impossible (graph : ByteGraph Byte)
    (cause : PhysicalByte → Rel Nat) (structureLaw : graph.CoherenceStructure)
    (coherence : graph.CoherenceAxiom cause) (id : Nat) (byte : PhysicalByte)
    (writing : ∃ value,graph.writes id byte value) : ¬cause byte id id := by
  rintro ordered
  obtain ⟨value,written⟩ := writing
  exact structureLaw.1 byte (.event id)
    (coherence id id byte value value written written ordered)

/-- Thus hiding internalFR in the operation projection preserves causal
compatibility for ALL pairs,not just morally-strong communication pairs.
This statement does not discard red's other internal RF/FR edges. -/
theorem facet_causal_compatibility_iff_operation (graph : ByteGraph Byte)
    (cause : PhysicalByte → Rel Nat) (structureLaw : graph.CoherenceStructure)
    (coherence : graph.CoherenceAxiom cause)
    (readSources : ∀ byte source read,graph.rf byte source read →
      graph.readsByte read byte ∧ graph.sourceExists byte source)
    (coSources : ∀ byte source target,graph.co byte source target →
      graph.sourceExists byte source ∧ graph.sourceExists byte target) :
    graph.FacetCausalCompatibility cause ↔ graph.OperationCausalCompatibility cause := by
  constructor
  · intro compatible byte first last communication backwards
    rcases communication with chosen | ordered | ⟨_,source,chosen,ordered⟩
    · have endpoints := readSources byte (.event first) last chosen
      exact compatible byte ⟨first,.write⟩ ⟨last,.read⟩
        (.readsFrom first last endpoints.2 endpoints.1 chosen) backwards
    · have endpoints := coSources byte (.event first) (.event last) ordered
      exact compatible byte ⟨first,.write⟩ ⟨last,.write⟩
        (.coherence first last endpoints.1 endpoints.2 ordered) backwards
    · have endpoints := readSources byte source first chosen
      have target := coSources byte source (.event last) ordered
      exact compatible byte ⟨first,.read⟩ ⟨last,.write⟩
        (.fromRead first last source endpoints.1 target.2 endpoints.2 chosen ordered) backwards
  · intro compatible byte first last communication backwards
    cases communication with
    | readsFrom write read _ _ chosen =>
      exact compatible byte write read (Or.inl chosen) backwards
    | coherence first last _ _ ordered =>
      exact compatible byte first last (Or.inr (Or.inl ordered)) backwards
    | fromRead read write source _ writing _ chosen ordered =>
      by_cases same : read=write
      · subst write
        exact graph.causal_write_self_impossible cause structureLaw coherence read byte writing backwards
      · exact compatible byte read write (Or.inr (Or.inr ⟨same,source,chosen,ordered⟩)) backwards

#print axioms causal_bundle_iff_facet_specification
#print axioms causal_write_self_impossible
#print axioms facet_causal_compatibility_iff_operation
end ByteGraph

theorem CandidateConstraints.facet_causality_guarantees
    {kernel : KernelLaunch} {execution : ObservedExecution kernel}
    {witness : ConsistencyWitness} (accepted : CandidateConstraints execution witness)
    (applicable : (witness.graph execution).toByteGraph.noMixedSizeRace
      (witness.graph execution).po (witness.cause execution)) :
    (witness.graph execution).toByteGraph.CausalWriteComparability (witness.cause execution) ∧
      (witness.graph execution).toByteGraph.FacetCausalCompatibility (witness.cause execution) ∧
      (witness.graph execution).toByteGraph.OperationCausalCompatibility (witness.cause execution) := by
  have laws := accepted.enabled_memory_laws applicable
  have facets := ((witness.graph execution).toByteGraph.causal_bundle_iff_facet_specification
    (witness.cause execution) laws.coherenceStructure
    accepted.coherenceEndpoints).mp
      ⟨laws.coherence,laws.readBeforeWrite,laws.writeBeforeRead⟩
  exact ⟨facets.1,facets.2,
    ((witness.graph execution).toByteGraph.facet_causal_compatibility_iff_operation
      (witness.cause execution) laws.coherenceStructure laws.coherence
      accepted.readsFromEndpoints accepted.coherenceEndpoints).mp facets.2⟩

theorem Consistent.facet_causality_guarantees
    {kernel : KernelLaunch} {execution : ObservedExecution kernel}
    (consistent : Consistent execution) :
    ∃ witness : ConsistencyWitness,CandidateConstraints execution witness ∧
      ((witness.graph execution).toByteGraph.noMixedSizeRace
        (witness.graph execution).po (witness.cause execution) →
      (witness.graph execution).toByteGraph.CausalWriteComparability (witness.cause execution) ∧
        (witness.graph execution).toByteGraph.FacetCausalCompatibility (witness.cause execution) ∧
        (witness.graph execution).toByteGraph.OperationCausalCompatibility (witness.cause execution)) := by
  obtain ⟨witness,accepted⟩ := consistent.witness
  exact ⟨witness,accepted,accepted.facet_causality_guarantees⟩

#print axioms CandidateConstraints.facet_causality_guarantees
#print axioms Consistent.facet_causality_guarantees
end PTX.Model
