import Common.Proof.Correspondence.CoherenceOrderSpecification

namespace PTX.Model
universe u

/-- The two data facets of one actual operation are distinct vertices here.
In the runtime graph an RMW still has only ONE operation identity. -/
inductive DataFacet where
  | read | write
  deriving DecidableEq,Repr

structure MemoryFacetVertex where
  operation : Nat
  facet : DataFacet
  deriving DecidableEq,Repr

namespace ByteGraph
variable {Byte : Type u}

/-- The three §8.9.7 byte-source communication forms on semantic data facets.
RMW internal reads are included here;Table20 external read classification
is compared separately in CommunicationOperationSpecification.
All accessed bytes/source endpoints are explicitly typed. Initialization
may be the earlier FR source;it is not a synthetic instruction vertex. -/
inductive ISATypedFacetCommunication (graph : ByteGraph Byte) :
    Rel MemoryFacetVertex where
  | writeRead (byte : PhysicalByte) (write read : Nat)
      (writing : ∃ value,graph.writes write byte value)
      (reading : graph.readsByte read byte)
      (chosen : graph.rf byte (.event write) read) :
      ISATypedFacetCommunication graph ⟨write,.write⟩ ⟨read,.read⟩
  | writeWrite (byte : PhysicalByte) (first last : Nat)
      (writingFirst : ∃ value,graph.writes first byte value)
      (writingLast : ∃ value,graph.writes last byte value)
      (ordered : graph.co byte (.event first) (.event last)) :
      ISATypedFacetCommunication graph ⟨first,.write⟩ ⟨last,.write⟩
  | readWrite (byte : PhysicalByte) (read write : Nat) (source : WriteSource)
      (reading : graph.readsByte read byte)
      (writing : ∃ value,graph.writes write byte value)
      (existing : graph.sourceExists byte source)
      (chosen : graph.rf byte source read)
      (ordered : graph.co byte source (.event write)) :
      ISATypedFacetCommunication graph ⟨read,.read⟩ ⟨write,.write⟩

/-- Projection to operation identities keeps WR and WW edges,including
their diagonal edges. Only an RW edge internal to one operation is hidden.
This avoids identifying an RMW's internal read-before-own-write with an
operation-level visibility cycle. -/
def ISAProjectedCommunication (graph : ByteGraph Byte) (first last : Nat) : Prop :=
  graph.ISATypedFacetCommunication ⟨first,.write⟩ ⟨last,.read⟩ ∨
  graph.ISATypedFacetCommunication ⟨first,.write⟩ ⟨last,.write⟩ ∨
  (first ≠ last ∧ graph.ISATypedFacetCommunication ⟨first,.read⟩ ⟨last,.write⟩)

/-- No source values are assumed equal:these are endpoint/source typing
obligations already enforced among the public22constraints. -/
theorem communication_iff_typed_facet_projection (graph : ByteGraph Byte)
    (readSources : ∀ byte source read,graph.rf byte source read →
      graph.readsByte read byte ∧ graph.sourceExists byte source)
    (coSources : ∀ byte source target,graph.co byte source target →
      graph.sourceExists byte source ∧ graph.sourceExists byte target)
    (first last : Nat) :
    graph.communication first last ↔ graph.ISAProjectedCommunication first last := by
  constructor
  · rintro ⟨byte,chosen | ordered | ⟨different,source,chosen,ordered⟩⟩
    · have endpoints := readSources byte (.event first) last chosen
      exact Or.inl (.writeRead byte first last endpoints.2 endpoints.1 chosen)
    · have endpoints := coSources byte (.event first) (.event last) ordered
      exact Or.inr (Or.inl (.writeWrite byte first last endpoints.1 endpoints.2 ordered))
    · have readEnds := readSources byte source first chosen
      have writeEnds := coSources byte source (.event last) ordered
      exact Or.inr (Or.inr ⟨different,
        .readWrite byte first last source readEnds.1 writeEnds.2 readEnds.2 chosen ordered⟩)
  · rintro (read | write | ⟨different,readWrite⟩)
    · cases read with
      | writeRead byte _ _ _ _ chosen => exact ⟨byte,Or.inl chosen⟩
    · cases write with
      | writeWrite byte _ _ _ _ ordered => exact ⟨byte,Or.inr (Or.inl ordered)⟩
    · cases readWrite with
      | readWrite byte _ _ source _ _ _ chosen ordered =>
        exact ⟨byte,Or.inr (Or.inr ⟨different,source,chosen,ordered⟩)⟩

/-- This is the exact representation difference,before using legality.
Self-RF and self-co are deliberately not erased by projection. -/
theorem facet_communication_iff_operation_or_internal_from_read (graph : ByteGraph Byte)
    (first last : Nat) :
    graph.facetCommunication first last ↔
      graph.communication first last ∨
        (first = last ∧ ∃ byte,graph.fr byte first last) := by
  classical
  constructor
  · rintro ⟨byte,read | write | readWrite⟩
    · exact Or.inl ⟨byte,Or.inl read⟩
    · exact Or.inl ⟨byte,Or.inr (Or.inl write)⟩
    · by_cases same : first = last
      · exact Or.inr ⟨same,byte,readWrite⟩
      · exact Or.inl ⟨byte,Or.inr (Or.inr ⟨same,readWrite⟩)⟩
  · rintro (⟨byte,read | write | ⟨_,readWrite⟩⟩ | ⟨_,byte,readWrite⟩)
    · exact ⟨byte,Or.inl read⟩
    · exact ⟨byte,Or.inr (Or.inl write)⟩
    · exact ⟨byte,Or.inr (Or.inr readWrite)⟩
    · exact ⟨byte,Or.inr (Or.inr readWrite)⟩

/-- A legal operation with an internal FR edge has both data facets:
it is an atomic/reduction RMW or the explicit non-atomic tensor-map update.
The latter is not assigned RMW atomicity or observation-hop privileges. -/
theorem internal_from_read_is_rmw_or_tensorMapReplace (graph : ByteGraph Byte)
    (wellFormed : ∀ id operation,graph.operation id = some operation → operation.wellFormed)
    (readSources : ∀ byte source read,graph.rf byte source read →
      graph.readsByte read byte ∧ graph.sourceExists byte source)
    (coSources : ∀ byte source target,graph.co byte source target →
      graph.sourceExists byte source ∧ graph.sourceExists byte target)
    (id : Nat) (byte : PhysicalByte) (internal : graph.fr byte id id) :
    graph.rmw id ∨ ∃ operation,graph.operation id=some operation ∧
      operation.kind=.tensorMapReplace := by
  obtain ⟨source,chosen,ordered⟩ := internal
  obtain ⟨_,reader,readFound,readAccess,readFacet,_⟩ := (readSources byte source id chosen).1
  obtain ⟨_,writer,writeFound,writeAccess,writeFacet,_⟩ := (coSources byte source (.event id) ordered).2
  have same := Option.some.inj (readFound.symm.trans writeFound)
  subst writer
  have legal := wellFormed id reader readFound
  cases kind : reader.kind with
  | load =>
    rw [MemoryOperation.wellFormed,kind] at legal
    have missing : reader.write = none := legal.2.2.1
    rw [missing] at writeFacet
    cases writeFacet
  | store =>
    rw [MemoryOperation.wellFormed,kind] at legal
    have missing : reader.read = none := legal.2.1
    rw [missing] at readFacet
    cases readFacet
  | atomic | reduction =>
    have shaped := legal
    rw [MemoryOperation.wellFormed,kind] at shaped
    exact Or.inl ⟨reader,readFound,shaped.2.1⟩
  | tensorMapReplace=>exact Or.inr ⟨reader,readFound,kind⟩

theorem communication_projection_omits_only_internal_read_write (graph : ByteGraph Byte)
    (wellFormed : ∀ id operation,graph.operation id = some operation → operation.wellFormed)
    (readSources : ∀ byte source read,graph.rf byte source read →
      graph.readsByte read byte ∧ graph.sourceExists byte source)
    (coSources : ∀ byte source target,graph.co byte source target →
      graph.sourceExists byte source ∧ graph.sourceExists byte target)
    (first last : Nat) (facet : graph.facetCommunication first last)
    (absent : ¬graph.communication first last) : first = last ∧
      (graph.rmw first ∨ ∃ operation,graph.operation first=some operation ∧
        operation.kind=.tensorMapReplace) := by
  rcases (graph.facet_communication_iff_operation_or_internal_from_read first last).mp facet with
    communication | ⟨same,byte,internal⟩
  · exact False.elim (absent communication)
  · subst last
    exact ⟨rfl,graph.internal_from_read_is_rmw_or_tensorMapReplace wellFormed readSources coSources first byte internal⟩

#print axioms communication_iff_typed_facet_projection
#print axioms facet_communication_iff_operation_or_internal_from_read
#print axioms internal_from_read_is_rmw_or_tensorMapReplace
#print axioms communication_projection_omits_only_internal_read_write
end ByteGraph
end PTX.Model
