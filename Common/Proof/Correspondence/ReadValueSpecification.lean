import Common.PTX.MemoryModel.Consistency

namespace PTX.Model.ByteGraph
universe u
variable {Byte : Type u}

/-- Paper §3: an untainted observed byte has exactly one selected source,
and the selected source supplies that observed value. The global mixed-size
applicability guard is deliberately outside this byte-local specification. -/
def PaperReadValueSpecification (g : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ read byte value,g.reads read byte value → ¬g.tainted po cause read byte →
    ∃ source,g.rf byte source read ∧ g.sourceValue byte source value ∧
      ∀ other,g.rf byte other read → other=source

/-- Combining source existence/uniqueness and agreement loses no admitted
relation: both formulations constrain the same rf on the same graph. -/
theorem read_source_value_iff_specification (g : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) :
    g.ReadSourceLaw po cause ∧ g.ValueAgreement po cause ↔
      g.PaperReadValueSpecification po cause := by
  constructor
  · rintro ⟨sources,values⟩ read byte value reading untainted
    obtain ⟨source,existsSource,selected,unique⟩:=
      sources read byte ⟨value,reading⟩ untainted
    exact ⟨source,selected,values read byte source value reading untainted selected,unique⟩
  · intro specification
    constructor
    · intro read byte reading untainted
      obtain ⟨value,reading⟩:=reading
      obtain ⟨source,selected,valueOfSource,unique⟩:=
        specification read byte value reading untainted
      exact ⟨source,⟨value,valueOfSource⟩,selected,unique⟩
    · intro read byte source value reading untainted selected
      obtain ⟨chosen,chosenSelected,chosenValue,unique⟩:=
        specification read byte value reading untainted
      have same:=unique source selected
      simpa only [same] using chosenValue

#print axioms read_source_value_iff_specification
end PTX.Model.ByteGraph

namespace PTX.Model

/-- The paper's read-value clause follows from the actual CandidateConstraints
memory field and its computed integrated cause. Taint and the global
no-mixed-size-race obligation are both retained. -/
theorem CandidateConstraints.paper_read_value {kernel : KernelLaunch}
    {e : ObservedExecution kernel} {w : ConsistencyWitness}
    (accepted : CandidateConstraints e w)
    (applicable : (w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e)) :
    (w.graph e).toByteGraph.PaperReadValueSpecification (w.graph e).po (w.cause e) := by
  have laws:=accepted.enabled_memory_laws applicable
  exact (ByteGraph.read_source_value_iff_specification _ _ _).mp ⟨laws.sources,laws.values⟩

/-- Unified consistency supplies one common witness for all protocols and
the guarded paper read-value clause; it does not select a new favorable rf. -/
theorem Consistent.paper_read_value {kernel : KernelLaunch}
    {e : ObservedExecution kernel} (accepted : Consistent e) :
    ∃ w : ConsistencyWitness,CandidateConstraints e w ∧
      ((w.graph e).toByteGraph.noMixedSizeRace (w.graph e).po (w.cause e) →
        (w.graph e).toByteGraph.PaperReadValueSpecification (w.graph e).po (w.cause e)) := by
  obtain ⟨w,constraints⟩:=accepted.witness
  exact ⟨w,constraints,constraints.paper_read_value⟩

#print axioms CandidateConstraints.paper_read_value
#print axioms Consistent.paper_read_value
end PTX.Model
