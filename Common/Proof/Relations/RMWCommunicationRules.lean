import Common.Proof.Correspondence.CommunicationFacetSpecification

namespace PTX.Model.ByteGraph
variable {Byte : Type}

theorem moral_memory_strength_symm (graph : ByteGraph Byte) (po : Rel Nat)
    (first last : Nat) (strong : graph.strong po first last) : graph.strong po last first := by
  obtain ⟨left,right,leftFound,rightFound,ordered,proxy,interval⟩ := strong
  refine ⟨right,left,rightFound,leftFound,?_,proxy.symm,?_⟩
  · rcases ordered with before | after | ⟨leftScope,rightScope,leftScoped,rightScoped,leftIncludes,rightIncludes⟩
    · exact Or.inr (Or.inl before)
    · exact Or.inl after
    · exact Or.inr (Or.inr ⟨rightScope,leftScope,rightScoped,leftScoped,rightIncludes,leftIncludes⟩)
  · intro a b ha hb
    have same := interval b a hb ha
    exact ⟨same.1.symm,same.2.1.symm,same.2.2.symm⟩

/-- An RMW's abstract read and write access the same physical byte,even
for noninjective virtual layouts;only its own equal virtual intervals are
used. This includes red's internal semantic read. -/
theorem rmw_read_has_write (graph : ByteGraph Byte) (id : Nat) (byte : PhysicalByte)
    (atomic : graph.rmw id) (reading : graph.readsByte id byte) :
    ∃ value,graph.writes id byte value := by
  obtain ⟨operation,found,kind,read,write,readFacet,writeFacet,interval⟩ := atomic
  obtain ⟨_,actual,actualFound,access,facet,address,valueAt,mapped⟩ := reading
  have same := Option.some.inj (found.symm.trans actualFound)
  subst actual
  have sameRead := Option.some.inj (readFacet.symm.trans facet)
  subst access
  have inside : read.footprint.contains address := by
    unfold MemoryAccess.atAddress at valueAt
    split at valueAt
    · assumption
    · cases valueAt
  have insideWrite : write.footprint.contains address :=
    Footprint.contains_of_complete write.footprint read.footprint
      ⟨interval.1.symm,interval.2.1.symm,interval.2.2.symm⟩ address inside
  obtain ⟨value,written⟩ := write.value_of_contains address insideWrite
  exact ⟨value,operation,found,write,writeFacet,address,written,mapped⟩

theorem sc_per_location_forbids_two_strong_communications (graph : ByteGraph Byte)
    (po : Rel Nat) (sc : graph.SCPerLocation po) (first last : Nat)
    (strong : graph.strong po first last)
    (before : graph.communication first last) (after : graph.communication last first) : False := by
  have reverse := graph.moral_memory_strength_symm po first last strong
  let slice : Nat → Prop := fun id => id=first ∨ id=last
  have pairwise : ∀ x y,slice x → slice y → x ≠ y → graph.strong po x y := by
    intro x y left right different
    rcases left with rfl | rfl <;> rcases right with rfl | rfl
    · exact False.elim (different rfl)
    · exact strong
    · exact reverse
    · exact False.elim (different rfl)
  apply sc slice pairwise first
  exact Rel.TC.tail
    (.edge ⟨Or.inl rfl,Or.inr ⟨strong,before⟩,Or.inr rfl⟩)
    ⟨Or.inr rfl,Or.inr ⟨reverse,after⟩,Or.inl rfl⟩

/-- A strong write read by an RMW precedes that RMW in coherence.
The opposite comparison would make the two literal communication edges
a forbidden same-location cycle. -/
theorem reads_from_into_rmw_implies_co (graph : ByteGraph Byte)
    (po : Rel Nat) (comparable : graph.CoherenceComparability po)
    (sc : graph.SCPerLocation po) (write atomic : Nat) (byte : PhysicalByte)
    (different : write ≠ atomic) (strong : graph.strong po write atomic)
    (writing : ∃ value,graph.writes write byte value)
    (atomicWriting : ∃ value,graph.writes atomic byte value)
    (chosen : graph.rf byte (.event write) atomic) :
    graph.co byte (.event write) (.event atomic) := by
  obtain ⟨leftValue,left⟩ := writing
  obtain ⟨rightValue,right⟩ := atomicWriting
  rcases comparable byte write atomic leftValue rightValue different left right strong with before | after
  · exact before
  · exact False.elim (graph.sc_per_location_forbids_two_strong_communications po sc write atomic strong
      ⟨byte,Or.inl chosen⟩ ⟨byte,Or.inr (Or.inl after)⟩)

/-- For a strong RMW/write pair,a from-read edge out of the internal
read already follows the RMW's write in co. This derives the redundancy
of red's internal read edge;it does not remove the RMWAtomicity law. -/
theorem from_read_out_of_rmw_implies_co (graph : ByteGraph Byte)
    (po : Rel Nat) (comparable : graph.CoherenceComparability po)
    (atomicity : graph.RMWAtomicity po) (atomic write : Nat) (byte : PhysicalByte)
    (different : atomic ≠ write) (strong : graph.strong po atomic write)
    (isAtomic : graph.rmw atomic) (atomicWriting : ∃ value,graph.writes atomic byte value)
    (writing : ∃ value,graph.writes write byte value)
    (fromRead : graph.fr byte atomic write) :
    graph.co byte (.event atomic) (.event write) := by
  obtain ⟨atomicValue,atomicWrite⟩ := atomicWriting
  obtain ⟨writeValue,writeAccess⟩ := writing
  rcases comparable byte atomic write atomicValue writeValue different atomicWrite writeAccess strong with before | after
  · exact before
  · obtain ⟨source,chosen,ordered⟩ := fromRead
    exact False.elim (atomicity atomic write byte byte source isAtomic strong
      ⟨atomicValue,atomicWrite⟩ ⟨writeValue,writeAccess⟩ after
      ⟨writeValue,writeAccess⟩ ordered chosen)

#print axioms moral_memory_strength_symm
#print axioms rmw_read_has_write
#print axioms sc_per_location_forbids_two_strong_communications
#print axioms reads_from_into_rmw_implies_co
#print axioms from_read_out_of_rmw_implies_co
end PTX.Model.ByteGraph
