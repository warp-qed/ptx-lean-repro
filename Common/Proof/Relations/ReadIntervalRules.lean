import Common.PTX.MemoryModel.Axioms.MemoryAxioms

namespace PTX.Model.ByteGraph
universe u
variable {Byte : Type u}

/-- A read between repeated uses of one byte observes the current write:
other actual writers are either causally before that write or causally after
the read. All hypotheses are proof obligations, not added memory rules. -/
theorem read_source_between_writes
    (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (laws : g.EnabledMemoryLaws po cause)
    (read write : Nat) (byte : PhysicalByte) (written : Byte)
    (reading : g.readsByte read byte) (untainted : ¬g.tainted po cause read byte)
    (writing : g.writes write byte written) (visible : cause byte write read)
    (bounded : ∀ other value,g.writes other byte value →
      other=write ∨ cause byte other write ∨ cause byte read other) :
    g.rf byte (.event write) read := by
  obtain ⟨source,existsSource,readsFrom,_⟩:=laws.sources read byte reading untainted
  cases source with
  | initial=>
    have initialBefore:=laws.coherenceStructure.2.2.2 byte write written writing
    exact False.elim (laws.writeBeforeRead write read byte .initial written
      writing reading visible initialBefore readsFrom)
  | event other=>
    obtain ⟨value,actual⟩:=existsSource
    rcases bounded other value actual with same | earlier | later
    · simpa only [same] using readsFrom
    · have coBefore:=laws.coherence other write byte value written actual writing earlier
      exact False.elim (laws.writeBeforeRead write read byte (.event other) written
        writing reading visible coBefore readsFrom)
    · exact False.elim (laws.readBeforeWrite read other byte reading ⟨value,actual⟩ later readsFrom)

theorem read_value_between_writes
    (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (laws : g.EnabledMemoryLaws po cause)
    (read write : Nat) (byte : PhysicalByte) (observed written : Byte)
    (reading : g.reads read byte observed) (untainted : ¬g.tainted po cause read byte)
    (writing : g.writes write byte written)
    (uniqueValue : ∀ value,g.writes write byte value → value=written)
    (visible : cause byte write read)
    (bounded : ∀ other value,g.writes other byte value →
      other=write ∨ cause byte other write ∨ cause byte read other) : observed=written := by
  have readsFrom:=read_source_between_writes g po cause laws read write byte written
    ⟨observed,reading⟩ untainted writing visible bounded
  exact uniqueValue observed (laws.values read byte (.event write) observed reading untainted readsFrom)

#print axioms read_source_between_writes
#print axioms read_value_between_writes
end PTX.Model.ByteGraph
