import Common.PTX.MemoryLaws

namespace PTX.Model
universe u
namespace ByteGraph
variable {Byte : Type u}

/-- One-byte communication edges, with initialization kept in rf/co rather
than invented as an executed thread operation. -/
def communication (g : ByteGraph Byte) (x y : Nat) : Prop :=
  ∃ b, g.rf b (.event x) y ∨
    g.co b (.event x) (.event y) ∨ g.fr b x y

/-- A location slice is selected before checking SC-per-location.
Pairwise moral strength is required for the whole slice, not only for edges
that happen to appear on one path. -/
def SCPerLocation (g : ByteGraph Byte) (po : Rel Nat) : Prop :=
  ∀ slice : Nat → Prop,
    (∀ x y, slice x → slice y → x ≠ y → g.strong po x y) →
    Rel.Acyclic (Rel.restrict
      (Rel.union po (Rel.inter (g.strong po) g.communication)) slice)

/-- Observation-order paths may be extended through an atomic RMW only.
Ordinary reads and writes are not arbitrary intermediate observation hops. -/
inductive Observation (g : ByteGraph Byte) (po : Rel Nat) : Rel Nat where
  | direct {w r} : g.strong po w r →
      (∃ b, g.rf b (.event w) r) → Observation g po w r
  | throughRMW {w a r} : Observation g po w a → g.rmw a →
      Observation g po a r → Observation g po w r

/-- Complete moral strength of an RMW rules out its own write as a source.
No ticket values or fixed thread count occur in this theorem. -/
theorem rmw_cannot_read_own_write (g : ByteGraph Byte) (po : Rel Nat)
    (hsc : g.SCPerLocation po) (a : Nat)
    (hstrong : g.strong po a a) (b : PhysicalByte) :
    ¬ g.rf b (.event a) a := by
  intro hrf
  have hslice : ∀ x y, x = a → y = a → x ≠ y → g.strong po x y := by
    intro x y hx hy hne
    exact False.elim (hne (hx.trans hy.symm))
  have hacyclic := hsc (fun x => x = a) hslice
  apply hacyclic a
  apply Rel.TC.edge
  exact ⟨rfl, Or.inr ⟨hstrong, ⟨b, Or.inl hrf⟩⟩, rfl⟩

/-- The initialization source cannot follow an actual write in coherence. -/
theorem initial_not_after_write (g : ByteGraph Byte)
    (hco : g.CoherenceStructure) (b : PhysicalByte) (w : Nat) (v : Byte)
    (hw : g.writes w b v) : ¬ g.co b (.event w) .initial := by
  intro hback
  have hforward := hco.2.2.2 b w v hw
  exact hco.1 b .initial (hco.2.1 b hforward hback)

#print axioms rmw_cannot_read_own_write
#print axioms initial_not_after_write
end ByteGraph
end PTX.Model
