import Kernels.AmpereTiledMatmul.GlobalRaceUniformityProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem memory_morally_strong_reversed (po : Rel Nat) (first second : Nat)
    (m n : MemoryOperation SymbolicByte) (strong : m.morallyStrong po first second n) :
    n.morallyStrong po second first m := by
  obtain ⟨ordered,proxy,intervals⟩:=strong
  refine ⟨?_,proxy.symm,?_⟩
  · rcases ordered with forward | backward | ⟨sm,sn,scopeM,scopeN,containsM,containsN⟩
    · exact Or.inr (Or.inl forward)
    · exact Or.inl backward
    · exact Or.inr (Or.inr ⟨sn,sm,scopeN,scopeM,containsN,containsM⟩)
  · intro a b firstSelected secondSelected
    have original:=intervals b a secondSelected firstSelected
    exact ⟨original.1.symm,original.2.1.symm,original.2.2.symm⟩

theorem byte_strong_reversed (g : ExecutionGraph SymbolicByte) (first second : Nat)
    (strong : g.toByteGraph.strong g.po first second) :
    g.toByteGraph.strong g.po second first := by
  obtain ⟨m,n,firstHere,secondHere,strong⟩:=strong
  exact ⟨n,m,secondHere,firstHere,memory_morally_strong_reversed g.po first second m n strong⟩

theorem data_race_reversed (g : ExecutionGraph SymbolicByte) (cause : PhysicalByte → Rel Nat)
    (first second : Nat) (race : g.toByteGraph.dataRace g.po cause first second) :
    g.toByteGraph.dataRace g.po cause second first := by
  obtain ⟨byte,conflict,noForward,noBackward,noStrong⟩:=race
  have overlap:=virtual_overlap_reversed g first second conflict.2.1
  have reversed : g.toByteGraph.conflictAt byte second first:=by
    refine ⟨Ne.symm conflict.1,overlap,?_⟩
    rcases conflict.2.2 with ⟨written,(reading | otherWritten)⟩ | ⟨reading,otherWritten⟩
    · exact Or.inr ⟨reading,written⟩
    · exact Or.inl ⟨otherWritten,Or.inr written⟩
    · exact Or.inl ⟨otherWritten,Or.inl reading⟩
  exact ⟨byte,reversed,noBackward,noForward,fun strong=>noStrong (byte_strong_reversed g second first strong)⟩

theorem uniform_size_reversed (g : ExecutionGraph SymbolicByte) (first second : Nat)
    (uniform : g.toByteGraph.uniformSize first second) :
    g.toByteGraph.uniformSize second first := by
  intro m n a b firstHere secondHere firstSelected secondSelected
  have original:=uniform n m b a secondHere firstHere secondSelected firstSelected
  exact ⟨original.1.symm,original.2.1.symm,original.2.2.symm⟩

#print axioms data_race_reversed
#print axioms uniform_size_reversed
end AmpereTiledMatmul.Verification
