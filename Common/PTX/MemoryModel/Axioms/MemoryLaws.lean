import Common.PTX.MemoryModel.ByteGraph

namespace PTX.Model
universe u
namespace ByteGraph
variable {Byte : Type u}

/-- Source existence and uniqueness for an untainted byte read.
This law is guarded by the caller's no-mixed-size-race obligation. -/
def ReadSourceLaw (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ r b, g.readsByte r b → ¬ g.tainted po cause r b →
    ∃ s, g.sourceExists b s ∧ g.rf b s r ∧
      ∀ t, g.rf b t r → t = s

def ValueAgreement (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ r b s v, g.reads r b v → ¬ g.tainted po cause r b →
    g.rf b s r → g.sourceValue b s v

/-- Coherence structure over each byte, including an explicit initial source.
Comparability of noninitial writes is supplied by the ordering layer. -/
def CoherenceStructure (g : ByteGraph Byte) : Prop :=
  (∀ b, Rel.Irreflexive (g.co b)) ∧
  (∀ b, Rel.Transitive (g.co b)) ∧
  (∀ b s t, g.co b s t → g.sourceExists b s ∧ g.sourceExists b t) ∧
  (∀ b w v, g.writes w b v → g.co b .initial (.event w))

/-- PTX ISA 9.4 §8.10.1: causal overlapping writes respect coherence. -/
def CoherenceAxiom (g : ByteGraph Byte) (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ x y b v w, g.writes x b v → g.writes y b w →
    cause b x y → g.co b (.event x) (.event y)

/-- §8.10.6, first clause. -/
def CausalityReadBeforeWrite (g : ByteGraph Byte) (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ r w b, g.readsByte r b → (∃ v, g.writes w b v) →
    cause b r w → ¬ g.rf b (.event w) r

/-- §8.10.6, second clause. This is the axiom from which a completed
observer's freshness must be derived; no expected output occurs in the rule. -/
def CausalityWriteBeforeRead (g : ByteGraph Byte) (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ w r b s v, g.writes w b v → g.readsByte r b →
    cause b w r → g.co b s (.event w) → ¬ g.rf b s r

/-- §8.10.3, single-copy atomicity, quantified over byte pairs.
No read may mix a morally-strong write with a coherence-earlier source. -/
def SingleCopyAtomicity (g : ByteGraph Byte) (po : Rel Nat) : Prop :=
  ∀ r w b c s, g.strong po r w →
    (∃ v, g.writes w b v) → (∃ v, g.writes w c v) →
    g.rf b (.event w) r → g.co c s (.event w) → ¬ g.rf c s r

/-- §8.10.3, RMW atomicity, quantified over all overlapping bytes.
A morally-strong earlier modification cannot be skipped by the RMW read. -/
def RMWAtomicity (g : ByteGraph Byte) (po : Rel Nat) : Prop :=
  ∀ a w b c s, g.rmw a → g.strong po a w →
    (∃ v, g.writes a b v) → (∃ v, g.writes w b v) →
    g.co b (.event w) (.event a) →
    (∃ v, g.writes w c v) → g.co c s (.event w) → ¬ g.rf c s a

end ByteGraph
end PTX.Model
