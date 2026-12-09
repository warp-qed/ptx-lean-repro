import Common.Proof.Execution.Memory.MemoryAccessRules

namespace PTX.Model.Footprint

/-- Checked allocation of every declared byte also covers any contained
virtual address, without requiring the layout to be injective. -/
theorem allocated_of_index (f : Footprint) (layout : Layout)
    (mapped : ∀ i : Fin f.size,(layout (f.byteAt i)).isSome=true) :
    f.allocated layout := by
  intro address inside
  let i : Fin f.size :=
    ⟨address.offset.toNat-f.base.toNat,by have h:=inside.2;omega⟩
  have sameSpace : (f.byteAt i).space=address.space:=inside.1.symm
  have sameOffset : (f.byteAt i).offset=address.offset := by
    apply BitVec.eq_of_toNat_eq
    rw [f.at_toNat]
    dsimp [i]
    have h:=inside.2
    omega
  have sameAddress : f.byteAt i=address := by
    cases address
    dsimp only at sameSpace sameOffset
    rw [←sameSpace,←sameOffset]
  have present:=mapped i
  rw [sameAddress] at present
  cases h : layout address with
  | none=>simp [h] at present
  | some byte=>exact ⟨byte,rfl⟩

theorem contains_of_complete (f g : Footprint) (same : f.completelyOverlap g)
    (address : ByteAddress) (inside : g.contains address) : f.contains address := by
  simpa only [contains,same.1,same.2.1,same.2.2] using inside

end PTX.Model.Footprint

namespace PTX.Model.MemoryAccess

theorem value_of_contains {Byte : Type} (access : MemoryAccess Byte)
    (address : ByteAddress) (inside : access.footprint.contains address) :
    ∃ value,access.atAddress address=some value := by
  classical
  unfold atAddress
  rw [dite_eq_left inside]
  exact ⟨_,rfl⟩

end PTX.Model.MemoryAccess

namespace PTX.Model.MachineState

/-- The allocation hypothesis used by the representation correspondence is
an actual makeMemoryAccess guard, not an added Kernel precondition. -/
theorem makeMemoryAccess_allocated (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (payload : EncodedScalar)
    (alignment : Nat) (access : MemoryAccess SymbolicByte)
    (success : makeMemoryAccess environment thread space raw payload alignment=.ok access) :
    access.footprint.allocated environment.layout := by
  obtain ⟨address,_,_,_,_,_,_,_,_,_,mapped⟩:=
    makeMemoryAccess_sound environment thread space raw payload alignment access success
  exact access.footprint.allocated_of_index environment.layout mapped

end PTX.Model.MachineState

namespace PTX.Model.ByteGraph
variable {Byte : Type}

/-- Independent operation-level reading of PTX9.4 §§8.2.1/8.7.1: distinct
operations overlap virtually and at least one operation has a write facet.
Physical rf/co indices do not occur in this specification. -/
def VirtualConflictSpecification (g : ByteGraph Byte) (x y : Nat) : Prop :=
  x≠y ∧ g.virtualOverlap x y ∧
    ((∃ op access,g.operation x=some op ∧ op.write=some access) ∨
     (∃ op access,g.operation y=some op ∧ op.write=some access))

/-- Physical-byte indexing loses no virtual conflict when actual operation
facets have a common interval and their virtual bytes are mapped. The shape
and allocation obligations are explicit; this does not certify the complete
race/taint/cause definitions or assume new Kernel Pre facts. -/
theorem conflict_iff_virtual_specification (g : ByteGraph Byte) (x y : Nat)
    (wellFormed : ∀ id op,(id=x ∨ id=y) → g.operation id=some op → op.wellFormed)
    (allocated : ∀ id op access,(id=x ∨ id=y) → g.operation id=some op →
      (op.read=some access ∨ op.write=some access) →
      access.footprint.allocated g.layout)
    (fixed : g.eventLayouts=none := by first | assumption | rfl) : g.conflict x y ↔ g.VirtualConflictSpecification x y := by
  rcases g with ⟨layout,initial,operation,rf,co,contexts⟩
  cases fixed
  let g : ByteGraph Byte := ⟨layout,initial,operation,rf,co,none⟩

  constructor
  · rintro ⟨byte,distinct,overlap,facets⟩
    refine ⟨distinct,overlap,?_⟩
    rcases facets with ⟨writing,_⟩ | ⟨_,writing⟩
    · obtain ⟨value,op,hop,access,hw,_⟩:=writing
      exact Or.inl ⟨op,access,hop,hw⟩
    · obtain ⟨value,op,hop,access,hw,_⟩:=writing
      exact Or.inr ⟨op,access,hop,hw⟩
  · rintro ⟨distinct,overlap,writing⟩
    obtain ⟨m,n,first,second,hx,hy,firstFacet,secondFacet,address,insideFirst,insideSecond⟩:=overlap
    have originalOverlap : g.virtualOverlap x y :=
      ⟨m,n,first,second,hx,hy,firstFacet,secondFacet,address,insideFirst,insideSecond⟩
    obtain ⟨byte,mapping⟩:=allocated x m first (Or.inl rfl) hx firstFacet address insideFirst
    rcases writing with ⟨op,writeAccess,hop,hw⟩ | ⟨op,writeAccess,hop,hw⟩
    · have same : op=m:=Option.some.inj (hop.symm.trans hx)
      subst op
      have interval:=MemoryOperation.wellFormed_same_interval m (wellFormed x m (Or.inl rfl) hx)
        writeAccess first (Or.inr hw) firstFacet
      have insideWrite:=Footprint.contains_of_complete _ _ interval address insideFirst
      obtain ⟨value,writeValue⟩:=writeAccess.value_of_contains address insideWrite
      obtain ⟨other,otherValue⟩:=second.value_of_contains address insideSecond
      have writeX : g.writes x byte value:=⟨m,hx,writeAccess,hw,address,writeValue,mapping⟩
      rcases secondFacet with read | write
      · have readY : g.reads y byte other:=⟨n,hy,second,read,address,otherValue,mapping⟩
        exact ⟨byte,distinct,originalOverlap,Or.inl ⟨⟨value,writeX⟩,Or.inl ⟨other,readY⟩⟩⟩
      · have writeY : g.writes y byte other:=⟨n,hy,second,write,address,otherValue,mapping⟩
        exact ⟨byte,distinct,originalOverlap,Or.inl ⟨⟨value,writeX⟩,Or.inr ⟨other,writeY⟩⟩⟩
    · have same : op=n:=Option.some.inj (hop.symm.trans hy)
      subst op
      have interval:=MemoryOperation.wellFormed_same_interval n (wellFormed y n (Or.inr rfl) hy)
        writeAccess second (Or.inr hw) secondFacet
      have insideWrite:=Footprint.contains_of_complete _ _ interval address insideSecond
      obtain ⟨value,writeValue⟩:=writeAccess.value_of_contains address insideWrite
      obtain ⟨other,otherValue⟩:=first.value_of_contains address insideFirst
      have writeY : g.writes y byte value:=⟨n,hy,writeAccess,hw,address,writeValue,mapping⟩
      rcases firstFacet with read | write
      · have readX : g.reads x byte other:=⟨m,hx,first,read,address,otherValue,mapping⟩
        exact ⟨byte,distinct,originalOverlap,Or.inr ⟨⟨other,readX⟩,value,writeY⟩⟩
      · have writeX : g.writes x byte other:=⟨m,hx,first,write,address,otherValue,mapping⟩
        exact ⟨byte,distinct,originalOverlap,Or.inl ⟨⟨other,writeX⟩,Or.inr ⟨value,writeY⟩⟩⟩

#print axioms conflict_iff_virtual_specification
#print axioms PTX.Model.MachineState.makeMemoryAccess_allocated
end PTX.Model.ByteGraph
