import Common.PTX.MemoryModel.ByteGraph
namespace PTX.Model.ByteGraph
universe u
variable {Byte : Type u}
theorem readonly_no_race_of_comparable
    (g : ByteGraph Byte) (po : Rel Nat) (cause : PhysicalByte → Rel Nat)
    (read write : Nat) (operation : MemoryOperation Byte)
    (found : g.operation read=some operation) (noWrites : operation.write=none)
    (comparable : ∀ byte readValue writeValue,g.reads read byte readValue →
      g.writes write byte writeValue → cause byte write read ∨ cause byte read write) :
    ¬g.dataRace po cause read write := by
  have noReadWrite (byte : PhysicalByte) (value : Byte) : ¬g.writes read byte value := by
    rintro ⟨actual,here,access,selected,physical⟩
    have equal:=Option.some.inj (here.symm.trans found)
    subst actual
    rw [noWrites] at selected
    cases selected
  rintro ⟨byte,conflict,incoming,outgoing,strong⟩
  rcases conflict.2.2 with ⟨⟨value,writeRead⟩,lastAccess⟩ | ⟨⟨readValue,reading⟩,⟨writeValue,writing⟩⟩
  · exact noReadWrite byte value writeRead
  · rcases comparable byte readValue writeValue reading writing with before | after
    · exact outgoing before
    · exact incoming after
#print axioms readonly_no_race_of_comparable
end PTX.Model.ByteGraph
