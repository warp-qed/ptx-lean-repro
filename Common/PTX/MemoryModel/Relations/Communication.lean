import Common.PTX.MemoryModel.Axioms.MemoryLaws

namespace PTX.Model
universe u
namespace ByteGraph
variable {Byte : Type u}

/-- Facet-level communication before identifying an RMW's read/write facets.
Kept explicitly for semantic comparison; `fr a a` can be the legal internal
read-to-write edge of one RMW and is not an operation-level cycle. -/
def facetCommunication (g : ByteGraph Byte) (x y : Nat) : Prop :=
  ∃ b, g.rf b (.event x) y ∨
    g.co b (.event x) (.event y) ∨ g.fr b x y

/-- One-byte communication between operation identities. Initialization remains
in rf/co. The two facets of one RMW share an identity in this representation:
exclude only its internal from-read edge, not self-rf or self-co. In particular,
an RMW reading its own write is still rejected by SC-per-location below.
The raw byte-level `fr := rf⁻¹;co` is unchanged. -/
def communication (g : ByteGraph Byte) (x y : Nat) : Prop :=
  ∃ b, g.rf b (.event x) y ∨
    g.co b (.event x) (.event y) ∨ (x ≠ y ∧ g.fr b x y)

/-- Read/write-separated, well-typed byte graphs retain exactly the original
communication relation. This includes separate copy load/store events:
the change removes no communication edge on such a graph. -/
theorem communication_iff_facets_of_separate (g : ByteGraph Byte)
    (separate : ∀ id b, g.readsByte id b → ∀ v, ¬g.writes id b v)
    (rfRead : ∀ b s r, g.rf b s r → g.readsByte r b)
    (coWrite : ∀ b s w, g.co b s (.event w) → ∃ v, g.writes w b v)
    (x y : Nat) : g.communication x y ↔ g.facetCommunication x y := by
  constructor
  · rintro ⟨b,hr | hc | ⟨_,hf⟩⟩
    · exact ⟨b,Or.inl hr⟩
    · exact ⟨b,Or.inr (Or.inl hc)⟩
    · exact ⟨b,Or.inr (Or.inr hf)⟩
  · rintro ⟨b,hr | hc | hf⟩
    · exact ⟨b,Or.inl hr⟩
    · exact ⟨b,Or.inr (Or.inl hc)⟩
    · refine ⟨b,Or.inr (Or.inr ⟨?_,hf⟩)⟩
      intro he
      subst y
      obtain ⟨source,hr,hc⟩ := hf
      obtain ⟨v,hw⟩ := coWrite b source x hc
      exact separate x b (rfRead b source x hr) v hw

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

#print axioms communication_iff_facets_of_separate
#print axioms rmw_cannot_read_own_write
#print axioms initial_not_after_write
end ByteGraph
end PTX.Model
