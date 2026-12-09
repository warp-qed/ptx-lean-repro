import Common.PTX.MemoryModel.ByteGraph
namespace PTX.Model.ByteGraph
universe u
variable {Byte : Type u}
theorem writeonly_no_race_of_comparable
    (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (first last : Nat) (firstOp lastOp : MemoryOperation Byte)
    (firstHere : g.operation first=some firstOp) (lastHere : g.operation last=some lastOp)
    (firstReadonly : firstOp.read=none) (lastReadonly : lastOp.read=none)
    (comparable : ∀ byte firstValue lastValue,g.writes first byte firstValue →
      g.writes last byte lastValue → first=last ∨ cause byte first last ∨ cause byte last first) :
    ¬g.dataRace po cause first last := by
  have noFirstRead (byte : PhysicalByte) (value : Byte) : ¬g.reads first byte value := by
    rintro ⟨operation,found,access,read,physical⟩
    have equal:=Option.some.inj (found.symm.trans firstHere)
    subst operation
    rw [firstReadonly] at read
    cases read
  have noLastRead (byte : PhysicalByte) (value : Byte) : ¬g.reads last byte value := by
    rintro ⟨operation,found,access,read,physical⟩
    have equal:=Option.some.inj (found.symm.trans lastHere)
    subst operation
    rw [lastReadonly] at read
    cases read
  rintro ⟨byte,conflict,forward,backward,strong⟩
  have both : (∃ value,g.writes first byte value) ∧ (∃ value,g.writes last byte value) := by
    rcases conflict.2.2 with ⟨firstWrite,lastAccess⟩ | ⟨⟨value,firstRead⟩,lastWrite⟩
    · rcases lastAccess with ⟨value,lastRead⟩ | lastWrite
      · exact False.elim (noLastRead byte value lastRead)
      · exact ⟨firstWrite,lastWrite⟩
    · exact False.elim (noFirstRead byte value firstRead)
  obtain ⟨⟨firstValue,firstWrite⟩,⟨lastValue,lastWrite⟩⟩:=both
  rcases comparable byte firstValue lastValue firstWrite lastWrite with same | before | after
  · exact conflict.1 same
  · exact forward before
  · exact backward after
#print axioms writeonly_no_race_of_comparable
end PTX.Model.ByteGraph
