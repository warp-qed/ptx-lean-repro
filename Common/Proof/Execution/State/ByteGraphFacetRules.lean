import Common.Proof.Execution.Memory.MemoryAccessRules
namespace PTX.Model.MemoryOperation

/-- A checked interval of a well-formed operation fixes the size/alignment
of all its other facets. This also covers read-modify-write operations. -/
theorem all_facet_shapes {Byte : Type} (operation : MemoryOperation Byte)
    (well : operation.wellFormed) (known : MemoryAccess Byte)
    (selected : operation.read=some known ∨ operation.write=some known)
    (width : Nat) (size : known.footprint.size=width) (aligned : known.footprint.base.toNat%width=0) :
    ∀ access,(operation.read=some access ∨ operation.write=some access) →
      access.footprint.size=width ∧ access.footprint.base.toNat%width=0:=by
  intro access actual
  have same:=wellFormed_same_interval operation well access known actual selected
  exact ⟨same.2.2.trans size,by simpa only [same.2.1] using aligned⟩

#print axioms all_facet_shapes
end PTX.Model.MemoryOperation
namespace PTX.Model.ByteGraph

/-- Both endpoints of a conflict really access its physical byte. Values
and read/write selection are retained, independent of rf/co/cause choices. -/
theorem conflictAt_access_endpoints {Byte : Type} (graph : ByteGraph Byte)
    (byte : PhysicalByte) (first second : Nat) (conflict : graph.conflictAt byte first second) :
    (∃ operation access value,graph.operation first=some operation ∧
      (operation.read=some access ∨ operation.write=some access) ∧ access.atPhysical (graph.layoutAt first) byte value) ∧
    (∃ operation access value,graph.operation second=some operation ∧
      (operation.read=some access ∨ operation.write=some access) ∧ access.atPhysical (graph.layoutAt second) byte value):=by
  have fromRead (id : Nat) (reading : ∃ value,graph.reads id byte value) :
      ∃ operation access value,graph.operation id=some operation ∧
        (operation.read=some access ∨ operation.write=some access) ∧ access.atPhysical (graph.layoutAt id) byte value:=by
    obtain ⟨value,operation,actual,access,selected,physical⟩:=reading
    exact ⟨operation,access,value,actual,Or.inl selected,physical⟩
  have fromWrite (id : Nat) (writing : ∃ value,graph.writes id byte value) :
      ∃ operation access value,graph.operation id=some operation ∧
        (operation.read=some access ∨ operation.write=some access) ∧ access.atPhysical (graph.layoutAt id) byte value:=by
    obtain ⟨value,operation,actual,access,selected,physical⟩:=writing
    exact ⟨operation,access,value,actual,Or.inr selected,physical⟩
  rcases conflict.2.2 with ⟨writing,(reading | otherWrite)⟩ | ⟨reading,writing⟩
  · exact ⟨fromWrite first writing,fromRead second reading⟩
  · exact ⟨fromWrite first writing,fromWrite second otherWrite⟩
  · exact ⟨fromRead first reading,fromWrite second writing⟩

#print axioms conflictAt_access_endpoints
end PTX.Model.ByteGraph
