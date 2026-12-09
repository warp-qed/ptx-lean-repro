import Common.Proof.Correspondence.MemoryStrengthSpecification
import Common.Proof.Correspondence.AtomicityAxiomCorrespondence

namespace PTX.Model.ByteGraph
universe u
variable {Byte : Type u}

/-- Moral memory strength with the supported ISA qualifier/scope clause
expanded. Proxy equality and the actual complete virtual intervals remain
explicit; no cross-alias equivalence is assumed. -/
def ExplicitScopedMemoryStrength (graph : ByteGraph Byte) (po : Rel Nat) (x y : Nat) : Prop :=
  ∃ left right,graph.operation x = some left ∧ graph.operation y = some right ∧
    ISAMemoryScopeOrProgramOrder po x y left right ∧
    left.attributes.proxy = right.attributes.proxy ∧
    (∀ a b,(left.read = some a ∨ left.write = some a) →
      (right.read = some b ∨ right.write = some b) →
      a.footprint.completelyOverlap b.footprint)

theorem strong_iff_explicit_scoped_memory_strength (graph : ByteGraph Byte)
    (po : Rel Nat) (x y : Nat) :
    graph.strong po x y ↔ graph.ExplicitScopedMemoryStrength po x y := by
  simp only [strong,ExplicitScopedMemoryStrength,memory_moral_strength_iff_explicit_scopes]

/-- PTX9.4 §8.9.6 and §8.10.1 in the paper's per-physical-byte order
representation. Initial-source minimality is the paper's explicit initial
memory convention,not an extra hardware write instruction. This does not
assert equivalence to an unindexed union of per-byte coherence relations. -/
structure ISAPerByteCoherenceSpecification (graph : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) : Prop where
  partialOrder : ∀ byte,Rel.Irreflexive (graph.co byte) ∧ Rel.Transitive (graph.co byte)
  writeSources : ∀ byte before after,graph.co byte before after →
    graph.sourceExists byte before ∧ graph.sourceExists byte after
  initialization : ∀ byte write value,graph.writes write byte value →
    graph.co byte .initial (.event write)
  morallyStrongWrites : ∀ byte first last leftValue rightValue,
    first ≠ last → graph.writes first byte leftValue → graph.writes last byte rightValue →
    graph.ExplicitScopedMemoryStrength po first last →
      graph.co byte (.event first) (.event last) ∨ graph.co byte (.event last) (.event first)
  causalWrites : ∀ byte first last leftValue rightValue,
    graph.writes first byte leftValue → graph.writes last byte rightValue → cause byte first last →
      graph.co byte (.event first) (.event last)
  racingWrites : ∀ byte first last leftValue rightValue,
    first ≠ last → graph.virtualOverlap first last →
    graph.writes first byte leftValue → graph.writes last byte rightValue →
    ¬cause byte first last → ¬cause byte last first →
    ¬graph.ExplicitScopedMemoryStrength po first last →
      ¬graph.co byte (.event first) (.event last) ∧ ¬graph.co byte (.event last) (.event first)

/-- Comparing the whole coherence bundle matters: endpoint typing makes
the original race exclusion on arbitrary memory pairs equivalent to the
literal write/write clause;no co edge on a read is silently ignored. -/
theorem coherence_bundle_iff_isa_per_byte_specification (graph : ByteGraph Byte)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat) :
    (graph.CoherenceStructure ∧ graph.CoherenceComparability po ∧
      graph.CoherenceRaceFreedom po cause ∧ graph.CoherenceAxiom cause) ↔
      graph.ISAPerByteCoherenceSpecification po cause := by
  constructor
  · rintro ⟨coStructure,comparable,races,causal⟩
    refine ⟨fun byte => ⟨coStructure.1 byte,coStructure.2.1 byte⟩,
      coStructure.2.2.1,coStructure.2.2.2,?_,?_,?_⟩
    · intro byte first last leftValue rightValue different left right strong
      exact comparable byte first last leftValue rightValue different left right
        ((graph.strong_iff_explicit_scoped_memory_strength po first last).mpr strong)
    · intro byte first last leftValue rightValue left right ordered
      exact causal first last byte leftValue rightValue left right ordered
    · intro byte first last leftValue rightValue different overlap left right
        noForward noBackward notStrong
      exact races byte first last
        ⟨⟨different,overlap,Or.inl ⟨⟨leftValue,left⟩,Or.inr ⟨rightValue,right⟩⟩⟩,
          noForward,noBackward,fun strong =>
            notStrong ((graph.strong_iff_explicit_scoped_memory_strength po first last).mp strong)⟩
  · intro specification
    refine ⟨⟨fun byte => (specification.partialOrder byte).1,
      (fun byte => (specification.partialOrder byte).2),
      specification.writeSources,specification.initialization⟩,?_,?_,?_⟩
    · intro byte first last leftValue rightValue different left right strong
      exact specification.morallyStrongWrites byte first last leftValue rightValue different left right
        ((graph.strong_iff_explicit_scoped_memory_strength po first last).mp strong)
    · intro byte first last race
      constructor
      · intro coherence
        obtain ⟨leftValue,left⟩ := (specification.writeSources byte _ _ coherence).1
        obtain ⟨rightValue,right⟩ := (specification.writeSources byte _ _ coherence).2
        exact (specification.racingWrites byte first last leftValue rightValue
          race.1.1 race.1.2.1 left right race.2.1 race.2.2.1
          (fun strong => race.2.2.2
            ((graph.strong_iff_explicit_scoped_memory_strength po first last).mpr strong))).1 coherence
      · intro coherence
        obtain ⟨rightValue,right⟩ := (specification.writeSources byte _ _ coherence).1
        obtain ⟨leftValue,left⟩ := (specification.writeSources byte _ _ coherence).2
        exact (specification.racingWrites byte first last leftValue rightValue
          race.1.1 race.1.2.1 left right race.2.1 race.2.2.1
          (fun strong => race.2.2.2
            ((graph.strong_iff_explicit_scoped_memory_strength po first last).mpr strong))).2 coherence
    · intro first last byte leftValue rightValue left right ordered
      exact specification.causalWrites byte first last leftValue rightValue left right ordered

#print axioms strong_iff_explicit_scoped_memory_strength
#print axioms coherence_bundle_iff_isa_per_byte_specification
end PTX.Model.ByteGraph

namespace PTX.Model

/-- Existing unified constraints supply the same candidate's complete
per-byte coherence order,under the ORIGINAL applicability guard. -/
theorem CandidateConstraints.isa_per_byte_coherence_guarantees
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness)
    (applicable : (witness.graph execution).toByteGraph.noMixedSizeRace
      (witness.graph execution).po (witness.cause execution)) :
    (witness.graph execution).toByteGraph.ISAPerByteCoherenceSpecification
      (witness.graph execution).po (witness.cause execution) := by
  have laws := accepted.enabled_memory_laws applicable
  exact ((witness.graph execution).toByteGraph.coherence_bundle_iff_isa_per_byte_specification
    (witness.graph execution).po (witness.cause execution)).mp
      ⟨laws.coherenceStructure,laws.coherenceComparability,laws.coherenceRaces,laws.coherence⟩

theorem Consistent.isa_per_byte_coherence_guarantees
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} (consistent : Consistent execution) :
    ∃ witness : ConsistencyWitness,CandidateConstraints execution witness ∧
      ((witness.graph execution).toByteGraph.noMixedSizeRace
        (witness.graph execution).po (witness.cause execution) →
      (witness.graph execution).toByteGraph.ISAPerByteCoherenceSpecification
        (witness.graph execution).po (witness.cause execution)) := by
  obtain ⟨witness,accepted⟩ := consistent.witness
  exact ⟨witness,accepted,accepted.isa_per_byte_coherence_guarantees⟩

#print axioms CandidateConstraints.isa_per_byte_coherence_guarantees
#print axioms Consistent.isa_per_byte_coherence_guarantees
end PTX.Model
