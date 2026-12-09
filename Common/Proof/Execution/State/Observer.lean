import Common.PTX.MemoryModel.Axioms.MemoryLaws

namespace PTX.Model
universe u
namespace ByteGraph
variable {Byte : Type u}

/-- Derive the chosen source of a read from source validity and causality.
The hypotheses must be discharged from actual synchronization/ordering when
assembling an execution. They are not kernel-specific consistency rules. -/
theorem observer_source_of_latest
    (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (sources : g.ReadSourceLaw po cause)
    (causality : g.CausalityWriteBeforeRead cause)
    (r w : Nat) (b : PhysicalByte) (written : Byte)
    (hread : g.readsByte r b)
    (huntainted : ¬ g.tainted po cause r b)
    (hwrite : g.writes w b written)
    (hvisible : cause b w r)
    (hlatest : ∀ s, g.sourceExists b s →
      s = .event w ∨ g.co b s (.event w)) :
    g.rf b (.event w) r := by
  obtain ⟨s, hs, hrf, _⟩ := sources r b hread huntainted
  rcases hlatest s hs with heq | hbefore
  · simpa only [heq] using hrf
  · exact False.elim (causality w r b s written hwrite hread hvisible hbefore hrf)

/-- The observed byte equals the actual last write, using the same generic
value-agreement and causality rules as every other read. -/
theorem observer_value_of_latest
    (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (sources : g.ReadSourceLaw po cause)
    (values : g.ValueAgreement po cause)
    (causality : g.CausalityWriteBeforeRead cause)
    (r w : Nat) (b : PhysicalByte) (observed written : Byte)
    (hread : g.reads r b observed)
    (huntainted : ¬ g.tainted po cause r b)
    (hwrite : g.writes w b written)
    (hwriteUnique : ∀ v, g.writes w b v → v = written)
    (hvisible : cause b w r)
    (hlatest : ∀ s, g.sourceExists b s →
      s = .event w ∨ g.co b s (.event w)) :
    observed = written := by
  have hr : g.readsByte r b := ⟨observed, hread⟩
  have hrf := observer_source_of_latest g po cause sources causality
    r w b written hr huntainted hwrite hvisible hlatest
  exact hwriteUnique observed (values r b (.event w) observed hread huntainted hrf)


/-- No executed write to a read byte: the only valid source is initialization.
This derives preservation instead of postulating an untouched-cell observer rule. -/
theorem observer_value_of_no_write
    (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (sources : g.ReadSourceLaw po cause)
    (values : g.ValueAgreement po cause)
    (r : Nat) (b : PhysicalByte) (observed : Byte)
    (hread : g.reads r b observed)
    (huntainted : ¬ g.tainted po cause r b)
    (hnone : ∀ w v, ¬ g.writes w b v) :
    observed = g.initial b := by
  obtain ⟨source, hsource, hrf, _⟩ :=
    sources r b ⟨observed, hread⟩ huntainted
  cases source with
  | initial =>
    exact (values r b .initial observed hread huntainted hrf).symm
  | event w =>
    obtain ⟨v, hv⟩ := hsource
    exact False.elim (hnone w v hv)

#print axioms observer_value_of_no_write

#print axioms observer_source_of_latest
#print axioms observer_value_of_latest
end ByteGraph
end PTX.Model
