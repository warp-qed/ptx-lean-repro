import Common.Proof.Correspondence.AddressIndexedMemorySpecification

namespace PTX.Model.ExecutionGraph

theorem raceAt_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) :
    graph.toByteGraph.raceAt graph.po (graph.wgmmaAwareCause barriers matching) byte x y ↔
      graph.AddressIndexedRaceAtSpecification barriers matching byte x y := by
  have cause (a b : Nat):=graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte a b
  simp only [ByteGraph.raceAt,AddressIndexedRaceAtSpecification,cause]

theorem dataRace_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) :
    graph.toByteGraph.dataRace graph.po (graph.wgmmaAwareCause barriers matching) x y ↔
      graph.AddressIndexedDataRaceSpecification barriers matching x y := by
  have racing (byte : PhysicalByte):=graph.raceAt_iff_address_indexed_specification valid wellFormed barriers matching byte x y
  simp only [ByteGraph.dataRace,AddressIndexedDataRaceSpecification,racing]

theorem noMixedSizeRace_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.toByteGraph.noMixedSizeRace graph.po (graph.wgmmaAwareCause barriers matching) ↔
      graph.AddressIndexedNoMixedSizeRaceSpecification barriers matching := by
  have racing (x y : Nat):=graph.dataRace_iff_address_indexed_specification valid wellFormed barriers matching x y
  simp only [ByteGraph.noMixedSizeRace,AddressIndexedNoMixedSizeRaceSpecification,racing]

theorem tainted_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (read : Nat) (byte : PhysicalByte) :
    graph.toByteGraph.tainted graph.po (graph.wgmmaAwareCause barriers matching) read byte ↔
      graph.AddressIndexedTaintSpecification barriers matching read byte := by
  have racing (x y : Nat):=graph.dataRace_iff_address_indexed_specification valid wellFormed barriers matching x y
  simp only [ByteGraph.tainted,AddressIndexedTaintSpecification,racing]

theorem read_source_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.toByteGraph.ReadSourceLaw graph.po (graph.wgmmaAwareCause barriers matching) ↔
      graph.AddressIndexedReadSourceSpecification barriers matching := by
  have taint (read : Nat) (byte : PhysicalByte):=graph.tainted_iff_address_indexed_specification valid wellFormed barriers matching read byte
  constructor
  · intro laws read byte reading untainted
    exact laws read byte reading (fun bad=>untainted ((taint read byte).mp bad))
  · intro laws read byte reading untainted
    exact laws read byte reading (fun bad=>untainted ((taint read byte).mpr bad))

theorem value_agreement_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.toByteGraph.ValueAgreement graph.po (graph.wgmmaAwareCause barriers matching) ↔
      graph.AddressIndexedValueAgreementSpecification barriers matching := by
  have taint (read : Nat) (byte : PhysicalByte):=graph.tainted_iff_address_indexed_specification valid wellFormed barriers matching read byte
  constructor
  · intro laws read byte source value reading untainted found
    exact laws read byte source value reading (fun bad=>untainted ((taint read byte).mp bad)) found
  · intro laws read byte source value reading untainted found
    exact laws read byte source value reading (fun bad=>untainted ((taint read byte).mpr bad)) found

theorem coherence_race_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.toByteGraph.CoherenceRaceFreedom graph.po (graph.wgmmaAwareCause barriers matching) ↔
      graph.AddressIndexedCoherenceRaceSpecification barriers matching := by
  constructor
  · intro laws byte x y racing
    exact laws byte x y ((graph.raceAt_iff_address_indexed_specification valid wellFormed barriers matching byte x y).mpr racing)
  · intro laws byte x y racing
    exact laws byte x y ((graph.raceAt_iff_address_indexed_specification valid wellFormed barriers matching byte x y).mp racing)

theorem coherence_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.toByteGraph.CoherenceAxiom (graph.wgmmaAwareCause barriers matching) ↔
      graph.AddressIndexedCoherenceSpecification barriers matching := by
  constructor
  · intro laws x y byte first last writing other cause
    exact laws x y byte first last writing other
      ((graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte x y).mpr cause)
  · intro laws x y byte first last writing other cause
    exact laws x y byte first last writing other
      ((graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte x y).mp cause)

theorem read_before_write_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.toByteGraph.CausalityReadBeforeWrite (graph.wgmmaAwareCause barriers matching) ↔
      graph.AddressIndexedReadBeforeWriteSpecification barriers matching := by
  constructor
  · intro laws read write byte reading writing cause
    exact laws read write byte reading writing
      ((graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte read write).mpr cause)
  · intro laws read write byte reading writing cause
    exact laws read write byte reading writing
      ((graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte read write).mp cause)

theorem write_before_read_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.toByteGraph.CausalityWriteBeforeRead (graph.wgmmaAwareCause barriers matching) ↔
      graph.AddressIndexedWriteBeforeReadSpecification barriers matching := by
  constructor
  · intro laws write read byte source value writing reading cause earlier
    exact laws write read byte source value writing reading
      ((graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte write read).mpr cause) earlier
  · intro laws write read byte source value writing reading cause earlier
    exact laws write read byte source value writing reading
      ((graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte write read).mp cause) earlier

theorem enabled_memory_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.toByteGraph.EnabledMemoryLaws graph.po (graph.wgmmaAwareCause barriers matching) ↔
      graph.AddressIndexedEnabledMemorySpecification barriers matching := by
  constructor
  · intro laws
    exact {
      sources := (graph.read_source_iff_address_indexed_specification valid wellFormed barriers matching).mp laws.sources
      values := (graph.value_agreement_iff_address_indexed_specification valid wellFormed barriers matching).mp laws.values
      coherenceStructure := laws.coherenceStructure
      coherenceComparability := laws.coherenceComparability
      coherenceRaces := (graph.coherence_race_iff_address_indexed_specification valid wellFormed barriers matching).mp laws.coherenceRaces
      coherence := (graph.coherence_iff_address_indexed_specification valid wellFormed barriers matching).mp laws.coherence
      singleCopy := laws.singleCopy
      rmw := laws.rmw
      scPerLocation := laws.scPerLocation
      readBeforeWrite := (graph.read_before_write_iff_address_indexed_specification valid wellFormed barriers matching).mp laws.readBeforeWrite
      writeBeforeRead := (graph.write_before_read_iff_address_indexed_specification valid wellFormed barriers matching).mp laws.writeBeforeRead
    }
  · intro laws
    exact {
      sources := (graph.read_source_iff_address_indexed_specification valid wellFormed barriers matching).mpr laws.sources
      values := (graph.value_agreement_iff_address_indexed_specification valid wellFormed barriers matching).mpr laws.values
      coherenceStructure := laws.coherenceStructure
      coherenceComparability := laws.coherenceComparability
      coherenceRaces := (graph.coherence_race_iff_address_indexed_specification valid wellFormed barriers matching).mpr laws.coherenceRaces
      coherence := (graph.coherence_iff_address_indexed_specification valid wellFormed barriers matching).mpr laws.coherence
      singleCopy := laws.singleCopy
      rmw := laws.rmw
      scPerLocation := laws.scPerLocation
      readBeforeWrite := (graph.read_before_write_iff_address_indexed_specification valid wellFormed barriers matching).mpr laws.readBeforeWrite
      writeBeforeRead := (graph.write_before_read_iff_address_indexed_specification valid wellFormed barriers matching).mpr laws.writeBeforeRead
    }

theorem memory_axioms_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.toByteGraph.MemoryAxioms graph.po (graph.wgmmaAwareCause barriers matching) ↔
      graph.AddressIndexedMemoryAxiomsSpecification barriers matching := by
  have guard:=graph.noMixedSizeRace_iff_address_indexed_specification valid wellFormed barriers matching
  have bundle:=graph.enabled_memory_iff_address_indexed_specification valid wellFormed barriers matching
  constructor
  · intro laws applicable
    exact bundle.mp (laws (guard.mpr applicable))
  · intro laws applicable
    exact bundle.mpr (laws (guard.mp applicable))

#print axioms cause_iff_address_indexed_specification
#print axioms dataRace_iff_address_indexed_specification
#print axioms noMixedSizeRace_iff_address_indexed_specification
#print axioms enabled_memory_iff_address_indexed_specification
#print axioms memory_axioms_iff_address_indexed_specification
end PTX.Model.ExecutionGraph
