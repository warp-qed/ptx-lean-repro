import Common.Proof
namespace PTX.Model.Tests.RMWCommunication

def issuer : Participant := .gpuThread ⟨⟨⟨0,0,0⟩,0⟩,0,0⟩
def access (word : BitVec 32) : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,4096,4,by decide,by decide⟩,integerBytes 4 word⟩
def atomic : MemoryOperation SymbolicByte :=
  ⟨issuer,.atomic,⟨.relaxed,some .gpu,.generic⟩,some (access 0),some (access 1)⟩

/-- A four-byte atomic increment from initialization. These relations include
the initial-to-RMW coherence edge; it must not be dropped to make SC hold. -/
def graph : ByteGraph SymbolicByte where
  layout := fun address => if address.space=.global 0 ∧
    4096 ≤ address.offset.toNat ∧ address.offset.toNat<4100 then
    some ⟨0,address.offset.toNat-4096⟩ else none
  initial := fun _ => .bits 0
  operation := fun id => if id=0 then some atomic else none
  rf := fun byte source read =>
    byte.allocation=0 ∧ byte.offset<4 ∧ source=.initial ∧ read=0
  co := fun byte source target =>
    byte.allocation=0 ∧ byte.offset<4 ∧ source=.initial ∧ target=.event 0

theorem atomic_well_formed : atomic.wellFormed := by
  exact ⟨⟨.gpu,rfl⟩,⟨Or.inl rfl,access 0,access 1,rfl,rfl,rfl,rfl,rfl⟩,
    by decide,by decide⟩

theorem atomic_is_rmw : graph.rmw 0 := by
  exact ⟨atomic,rfl,Or.inl rfl,access 0,access 1,rfl,rfl,rfl,rfl,rfl⟩

theorem atomic_is_strong_with_itself :
    graph.strong (fun _ _=>False) 0 0 := by
  refine ⟨atomic,atomic,rfl,rfl,Or.inr (Or.inr ?_),rfl,?_⟩
  · exact ⟨.gpu,.gpu,rfl,rfl,rfl,rfl⟩
  · intro a b ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;>
      simp only [atomic,Option.some.injEq] at ha hb <;>
      subst a <;> subst b <;> exact ⟨rfl,rfl,rfl⟩

theorem internal_from_read_kept (i : Fin 4) :
    graph.fr ⟨0,i.val⟩ 0 0 :=
  ⟨.initial,⟨rfl,i.isLt,rfl,rfl⟩,⟨rfl,i.isLt,rfl,rfl⟩⟩

theorem no_operation_communication (x y : Nat) :
    ¬ graph.communication x y := by
  rintro ⟨byte,hr | hc | ⟨hne,source,hr,hc⟩⟩
  · cases hr.2.2.1
  · cases hc.2.2.1
  · exact hne (hr.2.2.2.trans (WriteSource.event.inj hc.2.2.2).symm)

theorem initialized_atomic_sc_per_location :
    graph.SCPerLocation (fun _ _=>False) := by
  intro slice _ id path
  have impossible : Rel.Subset
      (Rel.restrict (Rel.union (fun _ _ : Nat=>False)
        (Rel.inter (graph.strong (fun _ _=>False)) graph.communication)) slice)
      (fun _ _=>False) := by
    rintro x y ⟨_,h,_⟩
    rcases h with hf | ⟨_,hc⟩
    · exact hf
    · exact no_operation_communication x y hc
  exact Rel.tc_of_transitive (fun {_ _ _} h _=>h) (Rel.tc_mono impossible path)

/-- Own-write RF remains forbidden; the correction is specific to the legal
internal FR facet, not a blanket removal of diagonal communication edges. -/
theorem own_write_still_forbidden (g : ByteGraph SymbolicByte)
    (po : Rel Nat) (sc : g.SCPerLocation po) (id : Nat)
    (strong : g.strong po id id) (byte : PhysicalByte) :
    ¬g.rf byte (.event id) id :=
  g.rmw_cannot_read_own_write po sc id strong byte

#print axioms atomic_well_formed
#print axioms atomic_is_rmw
#print axioms atomic_is_strong_with_itself
#print axioms internal_from_read_kept
#print axioms no_operation_communication
#print axioms initialized_atomic_sc_per_location
#print axioms own_write_still_forbidden
end PTX.Model.Tests.RMWCommunication
