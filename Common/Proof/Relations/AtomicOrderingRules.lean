import Common.PTX.MemoryModel.Axioms.MemoryAxioms

namespace PTX.Model.ByteGraph
universe u
variable {Byte : Type u}

theorem strong_communication_two_cycle_forbidden (g : ByteGraph Byte) (po : Rel Nat)
    (sc : g.SCPerLocation po) (x y : Nat)
    (hxy : g.strong po x y) (hyx : g.strong po y x)
    (cxy : g.communication x y) (cyx : g.communication y x) : False := by
  have pairwise : ∀ a b,(a=x ∨ a=y) → (b=x ∨ b=y) → a≠b → g.strong po a b := by
    intro a b ha hb hne
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hxy
    · exact hyx
    · exact False.elim (hne rfl)
  apply sc (fun a=>a=x ∨ a=y) pairwise x
  exact Rel.TC.tail (Rel.TC.edge ⟨Or.inl rfl,Or.inr ⟨hxy,cxy⟩,Or.inr rfl⟩)
    ⟨Or.inr rfl,Or.inr ⟨hyx,cyx⟩,Or.inl rfl⟩

#print axioms strong_communication_two_cycle_forbidden
end PTX.Model.ByteGraph
