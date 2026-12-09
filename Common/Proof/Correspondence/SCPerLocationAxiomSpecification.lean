import Common.Proof.Correspondence.AtomicityAxiomCorrespondence

namespace PTX.Model.ExecutionGraph

/-- PTX9.4 §8.10.5 stated literally on overlapping memory-operation slices:
overlapping po plus morally-strong communication has no cycle.
Communication/moral-strength primitives are reused;their own independent
encoding audit is separate from this clause's slice/edge comparison. -/
def ISASCPerLocationSpecification (graph : ExecutionGraph SymbolicByte) : Prop :=
  ∀ slice : Nat → Prop,
    (∀ id,slice id → ∃ operation,graph.memory? id=some operation) →
    (∀ x y,slice x → slice y → x≠y → graph.toByteGraph.virtualOverlap x y) →
    (∀ x y,slice x → slice y → x≠y → graph.toByteGraph.strong graph.po x y) →
    Rel.Acyclic (Rel.restrict
      (Rel.union (Rel.inter graph.po graph.toByteGraph.virtualOverlap)
        (Rel.inter (graph.toByteGraph.strong graph.po) graph.toByteGraph.communication)) slice)

theorem morally_strong_memory_operations_overlap (graph : ExecutionGraph SymbolicByte)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (x y : Nat) (strong : graph.toByteGraph.strong graph.po x y) :
    graph.toByteGraph.virtualOverlap x y := by
  obtain ⟨first,last,foundFirst,foundLast,strength⟩:=strong
  obtain ⟨source,sourceFacet⟩:=MemoryOperation.wellFormed_has_facet first (wellFormed x first foundFirst)
  obtain ⟨target,targetFacet⟩:=MemoryOperation.wellFormed_has_facet last (wellFormed y last foundLast)
  have interval:=strength.2.2 source target sourceFacet targetFacet
  let address:=source.footprint.byteAt ⟨0,source.footprint.positive⟩
  have inside : source.footprint.contains address:=source.footprint.at_mem ⟨0,source.footprint.positive⟩
  have destination : target.footprint.contains address := by
    refine ⟨inside.1.trans interval.1,?_,?_⟩
    · simpa only [←interval.2.1] using inside.2.1
    · simpa only [←interval.2.1,←interval.2.2] using inside.2.2
  exact ⟨first,last,source,target,foundFirst,foundLast,sourceFacet,targetFacet,address,inside,destination⟩

/-- Extra apparent slices containing nonmemory ids impose no new rule:
pairwise moral strength forces such a slice to a singleton,and the graph's
actual po is irreflexive while moral strength at a nonmemory id is false.
For real slices,every original po edge already has overlapping endpoints. -/
theorem sc_per_location_iff_isa_specification (graph : ExecutionGraph SymbolicByte)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed) :
    graph.toByteGraph.SCPerLocation graph.po ↔ graph.ISASCPerLocationSpecification := by
  classical
  constructor
  · intro original slice memory overlap strong x cycle
    apply original slice strong x
    exact Rel.tc_mono (fun {_ _} edge=>by
      obtain ⟨left,relation,right⟩:=edge
      refine ⟨left,?_,right⟩
      rcases relation with ⟨ordered,_⟩ | communication
      · exact Or.inl ordered
      · exact Or.inr communication) cycle
  · intro specification slice strong
    by_cases memory : ∀ id,slice id → ∃ operation,graph.memory? id=some operation
    · have overlap (x y : Nat) (left : slice x) (right : slice y) (different : x≠y) :
          graph.toByteGraph.virtualOverlap x y :=
        graph.morally_strong_memory_operations_overlap wellFormed x y (strong x y left right different)
      have acyclic:=specification slice memory overlap strong
      intro x cycle
      apply acyclic x
      exact Rel.tc_mono (fun {a b} edge=>by
        obtain ⟨left,relation,right⟩:=edge
        refine ⟨left,?_,right⟩
        rcases relation with ordered | communication
        · have different : a≠b := by
            intro same;subst b;exact graph.po_irreflexive a ordered
          exact Or.inl ⟨ordered,overlap a b left right different⟩
        · exact Or.inr communication) cycle
    · obtain ⟨ghost,missing⟩:=Classical.not_forall.mp memory
      have insideGhost : slice ghost := by
        by_contra outside
        exact missing (fun inside=>False.elim (outside inside))
      have absent : ¬∃ operation,graph.memory? ghost=some operation := by
        intro existsMemory;exact missing (fun _=>existsMemory)
      have onlyGhost (id : Nat) (inside : slice id) : id=ghost := by
        by_contra different
        obtain ⟨first,last,found,_⟩:=strong ghost id insideGhost inside (Ne.symm different)
        exact absent ⟨first,found⟩
      have noEdge (a b : Nat)
          (edge : Rel.restrict
            (Rel.union graph.po (Rel.inter (graph.toByteGraph.strong graph.po)
              graph.toByteGraph.communication)) slice a b) : False := by
        obtain ⟨left,relation,right⟩:=edge
        have sameA:=onlyGhost a left;have sameB:=onlyGhost b right
        subst a;subst b
        rcases relation with ordered | ⟨moral,communication⟩
        · exact graph.po_irreflexive ghost ordered
        · obtain ⟨first,last,found,_⟩:=moral
          exact absent ⟨first,found⟩
      intro x cycle
      cases cycle with
      | edge edge=>exact noEdge _ _ edge
      | tail path edge=>exact noEdge _ _ edge

#print axioms morally_strong_memory_operations_overlap
#print axioms sc_per_location_iff_isa_specification
end PTX.Model.ExecutionGraph

namespace PTX.Model.ObservedExecution
variable {kernel : KernelLaunch}

theorem graph_sc_per_location_iff_isa (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    (execution.toGraph rf co sc).toByteGraph.SCPerLocation (execution.toGraph rf co sc).po ↔
      (execution.toGraph rf co sc).ISASCPerLocationSpecification :=
  (execution.toGraph rf co sc).sc_per_location_iff_isa_specification
    (fun id operation found=>(execution.graph_memory_ready rf co sc id operation found).1)

end PTX.Model.ObservedExecution

namespace PTX.Model

theorem CandidateConstraints.isa_atomicity_and_sc_guarantees
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness)
    (applicable : (witness.graph execution).toByteGraph.noMixedSizeRace
      (witness.graph execution).po (witness.cause execution)) :
    (witness.graph execution).ISASingleCopyAtomicitySpecification ∧
      (witness.graph execution).ISARMWAtomicitySpecification ∧
      (witness.graph execution).ISASCPerLocationSpecification := by
  have atomicity:=accepted.isa_atomicity_guarantees applicable
  have laws:=accepted.enabled_memory_laws applicable
  exact ⟨atomicity.1,atomicity.2,
    (execution.graph_sc_per_location_iff_isa witness.rf witness.co witness.sc).mp laws.scPerLocation⟩

theorem Consistent.isa_atomicity_and_sc_guarantees
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} (consistent : Consistent execution) :
    ∃ witness : ConsistencyWitness,CandidateConstraints execution witness ∧
      ((witness.graph execution).toByteGraph.noMixedSizeRace (witness.graph execution).po (witness.cause execution) →
        (witness.graph execution).ISASingleCopyAtomicitySpecification ∧
        (witness.graph execution).ISARMWAtomicitySpecification ∧
        (witness.graph execution).ISASCPerLocationSpecification) := by
  obtain ⟨witness,accepted⟩:=consistent.witness
  exact ⟨witness,accepted,accepted.isa_atomicity_and_sc_guarantees⟩

#print axioms ObservedExecution.graph_sc_per_location_iff_isa
#print axioms CandidateConstraints.isa_atomicity_and_sc_guarantees
#print axioms Consistent.isa_atomicity_and_sc_guarantees
end PTX.Model
