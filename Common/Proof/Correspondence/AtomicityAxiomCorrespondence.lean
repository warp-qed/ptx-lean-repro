import Common.Proof.Correspondence.AtomicityAxiomSpecification

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- Moral strength plus actual read/write facets already supplies virtual
overlap. This derives the ISA clause's overlap premise rather than adding
it to Kernel Pre or ignoring operation/byte distinctions. -/
theorem strong_read_write_virtual_overlap (graph : ExecutionGraph Byte)
    (read write : Nat) (readByte writeByte : PhysicalByte)
    (strength : graph.toByteGraph.strong graph.po read write)
    (reading : graph.toByteGraph.readsByte read readByte)
    (writing : ∃ value,graph.toByteGraph.writes write writeByte value) :
    graph.toByteGraph.virtualOverlap read write := by
  obtain ⟨first,last,foundFirst,foundLast,strong⟩:=strength
  obtain ⟨_,actualRead,foundRead,readAccess,readFacet,_⟩:=reading
  have same:=Option.some.inj (foundRead.symm.trans foundFirst)
  subst actualRead
  obtain ⟨_,actualWrite,foundWrite,writeAccess,writeFacet,_⟩:=writing
  have same:=Option.some.inj (foundWrite.symm.trans foundLast)
  subst actualWrite
  have interval:=strong.2.2 readAccess writeAccess (Or.inl readFacet) (Or.inr writeFacet)
  let address:=readAccess.footprint.byteAt ⟨0,readAccess.footprint.positive⟩
  have inside : readAccess.footprint.contains address:=
    readAccess.footprint.at_mem ⟨0,readAccess.footprint.positive⟩
  have target : writeAccess.footprint.contains address := by
    refine ⟨inside.1.trans interval.1,?_,?_⟩
    · simpa only [←interval.2.1] using inside.2.1
    · simpa only [←interval.2.1,←interval.2.2] using inside.2.2
  exact ⟨first,last,readAccess,writeAccess,foundFirst,foundLast,
    Or.inl readFacet,Or.inr writeFacet,address,inside,target⟩

/-- PTX9.4 §8.10.3 Single-Copy Atomicity:the original cross-byte rule
iff prohibition of the two literal communications on shared bytes.
Endpoint typing is already one of the SAME public22constraints. -/
theorem single_copy_atomicity_iff_isa_specification (graph : ExecutionGraph Byte)
    (endpoints : graph.rfEndpoints) :
    graph.toByteGraph.SingleCopyAtomicity graph.po ↔ graph.ISASingleCopyAtomicitySpecification := by
  constructor
  · intro atomicity read write strong overlap bad
    obtain ⟨observed,earlier,source,readObserved,readEarlier,writeObserved,writeEarlier,
      sourceExists,rfObserved,rfEarlier,coEarlier⟩:=bad
    exact atomicity read write observed earlier source strong writeObserved writeEarlier rfObserved coEarlier rfEarlier
  · intro forbidden read write observed earlier source strong writeObserved writeEarlier rfObserved coEarlier rfEarlier
    have observedType:=endpoints observed (.event write) read rfObserved
    have earlierType:=endpoints earlier source read rfEarlier
    have overlap:=graph.strong_read_write_virtual_overlap read write observed observed strong observedType.1 writeObserved
    exact forbidden read write strong overlap
      ⟨observed,earlier,source,observedType.1,earlierType.1,writeObserved,writeEarlier,
        earlierType.2,rfObserved,rfEarlier,coEarlier⟩

/-- PTX9.4 §8.10.3 RMW Atomicity retains two possibly different shared
bytes,the actual RMW identity,rf/co and moral strength. The independent
mixed-size RMW serialization guarantee remains a separate paper/ISA boundary. -/
theorem rmw_atomicity_iff_isa_specification (graph : ExecutionGraph Byte)
    (endpoints : graph.rfEndpoints) :
    graph.toByteGraph.RMWAtomicity graph.po ↔ graph.ISARMWAtomicitySpecification := by
  constructor
  · intro atomicity atomic write rmw strong overlap bad
    obtain ⟨followed,earlier,source,atomicFollowed,writeFollowed,readEarlier,writeEarlier,
      sourceExists,rfEarlier,coEarlier,coFollowed⟩:=bad
    exact atomicity atomic write followed earlier source rmw strong atomicFollowed writeFollowed
      coFollowed writeEarlier coEarlier rfEarlier
  · intro forbidden atomic write followed earlier source rmw strong atomicFollowed writeFollowed
      coFollowed writeEarlier coEarlier rfEarlier
    have earlierType:=endpoints earlier source atomic rfEarlier
    have overlap:=graph.strong_read_write_virtual_overlap atomic write earlier earlier strong earlierType.1 writeEarlier
    exact forbidden atomic write rmw strong overlap
      ⟨followed,earlier,source,atomicFollowed,writeFollowed,earlierType.1,writeEarlier,
        earlierType.2,rfEarlier,coEarlier,coFollowed⟩

#print axioms strong_read_write_virtual_overlap
#print axioms single_copy_atomicity_iff_isa_specification
#print axioms rmw_atomicity_iff_isa_specification
end PTX.Model.ExecutionGraph

namespace PTX.Model

/-- The original applicability guard remains exactly where the paper puts it;
the SAME accepted candidate supplies the endpoint typing and both fields. -/
theorem CandidateConstraints.isa_atomicity_guarantees
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness)
    (applicable : (witness.graph execution).toByteGraph.noMixedSizeRace
      (witness.graph execution).po (witness.cause execution)) :
    (witness.graph execution).ISASingleCopyAtomicitySpecification ∧
      (witness.graph execution).ISARMWAtomicitySpecification := by
  have laws:=accepted.enabled_memory_laws applicable
  exact ⟨((witness.graph execution).single_copy_atomicity_iff_isa_specification accepted.readsFromEndpoints).mp laws.singleCopy,
    ((witness.graph execution).rmw_atomicity_iff_isa_specification accepted.readsFromEndpoints).mp laws.rmw⟩

theorem Consistent.isa_atomicity_guarantees
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} (consistent : Consistent execution) :
    ∃ witness : ConsistencyWitness,CandidateConstraints execution witness ∧
      ((witness.graph execution).toByteGraph.noMixedSizeRace (witness.graph execution).po (witness.cause execution) →
        (witness.graph execution).ISASingleCopyAtomicitySpecification ∧
          (witness.graph execution).ISARMWAtomicitySpecification) := by
  obtain ⟨witness,accepted⟩:=consistent.witness
  exact ⟨witness,accepted,accepted.isa_atomicity_guarantees⟩

#print axioms CandidateConstraints.isa_atomicity_guarantees
#print axioms Consistent.isa_atomicity_guarantees
end PTX.Model
