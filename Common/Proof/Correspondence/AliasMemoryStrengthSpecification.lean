import Common.Proof.Correspondence.CommunicationOperationSpecification

namespace PTX.Model.Footprint

def startAddress (footprint : Footprint) : ByteAddress :=
  ⟨footprint.space,footprint.base⟩

theorem start_address_contained (footprint : Footprint) :
    footprint.contains footprint.startAddress := by
  refine ⟨rfl,Nat.le_refl _,?_⟩
  change footprint.base.toNat < footprint.base.toNat+footprint.size
  have positive := footprint.positive
  omega

/-- Identity of the physical location in §8.2:translated starting byte
and declared access width. This does not assert that an arbitrary Layout
is a hardware page table or that every mapped byte is affine. -/
def ISAPhysicalLocationIdentical (layout : Layout) (first last : Footprint) : Prop :=
  first.size=last.size ∧
    ∃ byte,layout first.startAddress=some byte ∧ layout last.startAddress=some byte

/-- §8.6 treats distinct virtual aliases as different proxies even when
the access method is generic. This is its pairwise address condition,
kept separate from coarse generic/async/tensormap proxy labels. -/
def ISASameAddressProxy (first last : Footprint) : Prop :=
  first.space=last.space ∧ first.base=last.base

theorem complete_interval_iff_physical_location_and_address_proxy
    (layout : Layout) (first last : Footprint)
    (allocated : first.allocated layout) :
    first.completelyOverlap last ↔
      first.ISAPhysicalLocationIdentical layout last ∧ first.ISASameAddressProxy last := by
  constructor
  · rintro ⟨space,base,width⟩
    obtain ⟨byte,mapped⟩ := allocated first.startAddress first.start_address_contained
    refine ⟨⟨width,byte,mapped,?_⟩,space,base⟩
    simpa only [startAddress,←space,←base] using mapped
  · rintro ⟨⟨width,_⟩,space,base⟩
    exact ⟨space,base,width⟩

end PTX.Model.Footprint

namespace PTX.Model.MemoryOperation
variable {Byte : Type}

/-- The memory-only §8.7 clauses with explicit §8.4/8.5 scope sets,
physical start/width identity and §8.6 virtual-alias proxy condition.
Physical identity alone cannot create moral strength across aliases. -/
def ISAAliasAwareMoralStrength (layout : Layout) (po : Rel Nat) (first last : Nat)
    (left right : MemoryOperation Byte) : Prop :=
  ISAMemoryScopeOrProgramOrder po first last left right ∧
    left.attributes.proxy=right.attributes.proxy ∧
    ∀ a b,(left.read=some a ∨ left.write=some a) →
      (right.read=some b ∨ right.write=some b) →
      a.footprint.ISAPhysicalLocationIdentical layout b.footprint ∧
        a.footprint.ISASameAddressProxy b.footprint

theorem morally_strong_iff_alias_aware_physical_specification
    (layout : Layout) (po : Rel Nat) (first last : Nat)
    (left right : MemoryOperation Byte)
    (allocated : ∀ access,(left.read=some access ∨ left.write=some access) →
      access.footprint.allocated layout) :
    left.morallyStrong po first last right ↔
      left.ISAAliasAwareMoralStrength layout po first last right := by
  rw [memory_moral_strength_iff_explicit_scopes]
  constructor
  · rintro ⟨scope,proxy,interval⟩
    refine ⟨scope,proxy,?_⟩
    intro a b firstFacet lastFacet
    exact (a.footprint.complete_interval_iff_physical_location_and_address_proxy
      layout b.footprint (allocated a firstFacet)).mp (interval a b firstFacet lastFacet)
  · rintro ⟨scope,proxy,physical⟩
    refine ⟨scope,proxy,?_⟩
    intro a b firstFacet lastFacet
    exact (a.footprint.complete_interval_iff_physical_location_and_address_proxy
      layout b.footprint (allocated a firstFacet)).mpr (physical a b firstFacet lastFacet)

end PTX.Model.MemoryOperation

namespace PTX.Model.ByteGraph
variable {Byte : Type}

def ISAAliasAwareMemoryStrength (graph : ByteGraph Byte) (po : Rel Nat)
    (first last : Nat) : Prop :=
  ∃ left right,graph.operation first=some left ∧ graph.operation last=some right ∧
    left.ISAAliasAwareMoralStrength graph.layout po first last right

theorem strong_iff_alias_aware_physical_specification (graph : ByteGraph Byte)
    (po : Rel Nat)
    (allocated : ∀ id operation access,graph.operation id=some operation →
      (operation.read=some access ∨ operation.write=some access) →
        access.footprint.allocated graph.layout)
    (first last : Nat)
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    graph.strong po first last ↔ graph.ISAAliasAwareMemoryStrength po first last := by
  constructor
  · rintro ⟨left,right,leftFound,rightFound,strong⟩
    exact ⟨left,right,leftFound,rightFound,
      (left.morally_strong_iff_alias_aware_physical_specification graph.layout po first last right
        (fun access facet=>allocated first left access leftFound facet)).mp strong⟩
  · rintro ⟨left,right,leftFound,rightFound,strong⟩
    exact ⟨left,right,leftFound,rightFound,
      (left.morally_strong_iff_alias_aware_physical_specification graph.layout po first last right
        (fun access facet=>allocated first left access leftFound facet)).mpr strong⟩

end PTX.Model.ByteGraph

namespace PTX.Model.ObservedExecution
variable {kernel : KernelLaunch}

/-- Every current Opcode's actual access allocation supplies the start
mapping. No Pre,Consistent,Complete,injective Layout or global uniform
cause assumption is needed. -/
theorem graph_strong_iff_alias_aware_physical_specification
    (execution : ObservedExecution kernel)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first last : Nat) :
    (execution.toGraph rf co sc).toByteGraph.strong (execution.toGraph rf co sc).po first last ↔
      (execution.toGraph rf co sc).toByteGraph.ISAAliasAwareMemoryStrength
        (execution.toGraph rf co sc).po first last :=
  (execution.toGraph rf co sc).toByteGraph.strong_iff_alias_aware_physical_specification
    (execution.toGraph rf co sc).po
    (fun id operation access found facet =>
      (execution.graph_memory_ready rf co sc id operation found).2 access facet) first last

#print axioms PTX.Model.Footprint.complete_interval_iff_physical_location_and_address_proxy
#print axioms PTX.Model.MemoryOperation.morally_strong_iff_alias_aware_physical_specification
#print axioms PTX.Model.ByteGraph.strong_iff_alias_aware_physical_specification
#print axioms graph_strong_iff_alias_aware_physical_specification
end PTX.Model.ObservedExecution
