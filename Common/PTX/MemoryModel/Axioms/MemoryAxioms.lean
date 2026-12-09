import Common.PTX.MemoryModel.Axioms.MemoryLaws
import Common.PTX.MemoryModel.Relations.Communication

namespace PTX.Model
universe u
namespace ByteGraph
variable {Byte : Type u}

/-- §8.9.6: morally strong overlapping modifications are comparable in co.
Causal comparability is directed by CoherenceAxiom rather than guessed here. -/
def CoherenceComparability (g : ByteGraph Byte) (po : Rel Nat) : Prop :=
  ∀ b x y vx vy, x ≠ y → g.writes x b vx → g.writes y b vy →
    g.strong po x y →
    g.co b (.event x) (.event y) ∨ g.co b (.event y) (.event x)

/-- Racy writes remain unrelated in the partial coherence order. -/
def CoherenceRaceFreedom (g : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ b x y, g.raceAt po cause b x y →
    ¬ g.co b (.event x) (.event y) ∧ ¬ g.co b (.event y) (.event x)

/-- Common memory constraints in the no-mixed-size-race regime. The complete
execution predicate must additionally compute actual causality and validate
all instruction-specific synchronization/collective protocols. This record is
not that complete predicate. No NTA or Fence-SC axiom is introduced. -/
structure EnabledMemoryLaws (g : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) : Prop where
  sources : g.ReadSourceLaw po cause
  values : g.ValueAgreement po cause
  coherenceStructure : g.CoherenceStructure
  coherenceComparability : g.CoherenceComparability po
  coherenceRaces : g.CoherenceRaceFreedom po cause
  coherence : g.CoherenceAxiom cause
  singleCopy : g.SingleCopyAtomicity po
  rmw : g.RMWAtomicity po
  scPerLocation : g.SCPerLocation po
  readBeforeWrite : g.CausalityReadBeforeWrite cause
  writeBeforeRead : g.CausalityWriteBeforeRead cause

/-- Both source/value guarantees and memory axioms share the paper's global
applicability condition. Mixed-size races do not silently retain stronger
value or atomicity guarantees. Construct protocols are checked separately. -/
def MemoryAxioms (g : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  g.noMixedSizeRace po cause → g.EnabledMemoryLaws po cause

theorem strong_writes_co_comparable (g : ByteGraph Byte)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (axioms : g.MemoryAxioms po cause) (hnomixed : g.noMixedSizeRace po cause)
    (b : PhysicalByte) (x y : Nat) (vx vy : Byte)
    (hne : x ≠ y) (hx : g.writes x b vx) (hy : g.writes y b vy)
    (hstrong : g.strong po x y) :
    g.co b (.event x) (.event y) ∨ g.co b (.event y) (.event x) :=
  (axioms hnomixed).coherenceComparability b x y vx vy hne hx hy hstrong

theorem racing_writes_not_co (g : ByteGraph Byte)
    (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (axioms : g.MemoryAxioms po cause) (hnomixed : g.noMixedSizeRace po cause)
    (b : PhysicalByte) (x y : Nat) (hrace : g.raceAt po cause b x y) :
    ¬ g.co b (.event x) (.event y) ∧ ¬ g.co b (.event y) (.event x) :=
  (axioms hnomixed).coherenceRaces b x y hrace

end ByteGraph
end PTX.Model
