import Common.PTX.Composition.ProtocolView
import Common.PTX.MemoryModel.Axioms.MemoryAxioms

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- Morally-strong MEMORY endpoints keep exactly the original po and scopes.
Foreign nonmemory padding cannot change this byte-level relation. -/
theorem forLaunchProtocols_memory_strong (graph : ExecutionGraph Byte) (launch : LaunchId)
    (first last : Nat) :
    graph.toByteGraph.strong (graph.forLaunchProtocols launch).po first last ↔
      graph.toByteGraph.strong graph.po first last := by
  constructor
  · rintro ⟨left,right,firstMemory,lastMemory,strong⟩
    have forward:=forLaunchProtocols_po_memory graph launch first last left right firstMemory lastMemory
    have reverse:=forLaunchProtocols_po_memory graph launch last first right left lastMemory firstMemory
    exact ⟨left,right,firstMemory,lastMemory,by
      simpa only [MemoryOperation.morallyStrong,forward,reverse] using strong⟩
  · rintro ⟨left,right,firstMemory,lastMemory,strong⟩
    have forward:=forLaunchProtocols_po_memory graph launch first last left right firstMemory lastMemory
    have reverse:=forLaunchProtocols_po_memory graph launch last first right left lastMemory firstMemory
    exact ⟨left,right,firstMemory,lastMemory,by
      simpa only [MemoryOperation.morallyStrong,forward,reverse] using strong⟩

theorem forLaunchProtocols_memory_race (graph : ExecutionGraph Byte) (launch : LaunchId)
    (cause : PhysicalByte → Rel Nat) (byte : PhysicalByte) (first last : Nat) :
    graph.toByteGraph.raceAt (graph.forLaunchProtocols launch).po cause byte first last ↔
      graph.toByteGraph.raceAt graph.po cause byte first last := by
  simp only [ByteGraph.raceAt,forLaunchProtocols_memory_strong]

theorem forLaunchProtocols_memory_dataRace (graph : ExecutionGraph Byte) (launch : LaunchId)
    (cause : PhysicalByte → Rel Nat) (first last : Nat) :
    graph.toByteGraph.dataRace (graph.forLaunchProtocols launch).po cause first last ↔
      graph.toByteGraph.dataRace graph.po cause first last := by
  simp only [ByteGraph.dataRace,forLaunchProtocols_memory_race]

/-- The guard remains the WHOLE shared graph's mixed-size condition,not a
condition computed after discarding older launches' memory accesses. -/
theorem forLaunchProtocols_noMixedSizeRace (graph : ExecutionGraph Byte) (launch : LaunchId)
    (cause : PhysicalByte → Rel Nat) :
    (graph.forLaunchProtocols launch).toByteGraph.noMixedSizeRace
        (graph.forLaunchProtocols launch).po cause ↔
      graph.toByteGraph.noMixedSizeRace graph.po cause := by
  simp only [forLaunchProtocols_byteGraph,ByteGraph.noMixedSizeRace,
    forLaunchProtocols_memory_dataRace]

/-- Both read/write and write/write taint branches remain those of the same
shared graph,for any supplied cause. This does not assemble stream cause. -/
theorem forLaunchProtocols_tainted (graph : ExecutionGraph Byte) (launch : LaunchId)
    (cause : PhysicalByte → Rel Nat) (read : Nat) (byte : PhysicalByte) :
    (graph.forLaunchProtocols launch).toByteGraph.tainted
        (graph.forLaunchProtocols launch).po cause read byte ↔
      graph.toByteGraph.tainted graph.po cause read byte := by
  simp only [forLaunchProtocols_byteGraph,ByteGraph.tainted,
    forLaunchProtocols_memory_dataRace]

#print axioms forLaunchProtocols_memory_strong
#print axioms forLaunchProtocols_noMixedSizeRace
#print axioms forLaunchProtocols_tainted
end PTX.Model.ExecutionGraph
