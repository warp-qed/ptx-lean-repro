import Common.Proof.Correspondence.AddressIndexedCausalitySpecification

namespace PTX.Model.ExecutionGraph

/-- All predicates in this file are comparison specifications. The byte
index remains in race and in every causality axiom;none is substituted into
CandidateConstraints or used as an extra admission/Pre condition. -/
def AddressIndexedRaceAtSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) : Prop :=
  graph.toByteGraph.conflictAt byte x y ∧
    ¬graph.AddressIndexedCausalitySpecification barriers matching byte x y ∧
    ¬graph.AddressIndexedCausalitySpecification barriers matching byte y x ∧
    ¬graph.toByteGraph.strong graph.po x y

def AddressIndexedDataRaceSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) : Prop :=
  ∃ byte,graph.AddressIndexedRaceAtSpecification barriers matching byte x y

def AddressIndexedNoMixedSizeRaceSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ x y,graph.AddressIndexedDataRaceSpecification barriers matching x y → graph.toByteGraph.uniformSize x y

def AddressIndexedTaintSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (read : Nat) (byte : PhysicalByte) : Prop :=
  (∃ write value,graph.toByteGraph.writes write byte value ∧
    graph.AddressIndexedDataRaceSpecification barriers matching read write ∧ graph.toByteGraph.uniformSize read write) ∨
  (∃ write other value otherValue,graph.toByteGraph.writes write byte value ∧
    graph.toByteGraph.writes other byte otherValue ∧
    graph.AddressIndexedDataRaceSpecification barriers matching write other ∧ graph.toByteGraph.uniformSize write other)

def AddressIndexedReadSourceSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ read byte,graph.toByteGraph.readsByte read byte →
    ¬graph.AddressIndexedTaintSpecification barriers matching read byte →
    ∃ source,graph.toByteGraph.sourceExists byte source ∧ graph.rf byte source read ∧
      ∀ other,graph.rf byte other read → other=source

def AddressIndexedValueAgreementSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ read byte source value,graph.toByteGraph.reads read byte value →
    ¬graph.AddressIndexedTaintSpecification barriers matching read byte →
    graph.rf byte source read → graph.toByteGraph.sourceValue byte source value

def AddressIndexedCoherenceRaceSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ byte x y,graph.AddressIndexedRaceAtSpecification barriers matching byte x y →
    ¬graph.co byte (.event x) (.event y) ∧ ¬graph.co byte (.event y) (.event x)

def AddressIndexedCoherenceSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ x y byte first last,graph.toByteGraph.writes x byte first → graph.toByteGraph.writes y byte last →
    graph.AddressIndexedCausalitySpecification barriers matching byte x y →
      graph.co byte (.event x) (.event y)

def AddressIndexedReadBeforeWriteSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ read write byte,graph.toByteGraph.readsByte read byte → (∃ value,graph.toByteGraph.writes write byte value) →
    graph.AddressIndexedCausalitySpecification barriers matching byte read write →
      ¬graph.rf byte (.event write) read

def AddressIndexedWriteBeforeReadSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ write read byte source value,graph.toByteGraph.writes write byte value → graph.toByteGraph.readsByte read byte →
    graph.AddressIndexedCausalitySpecification barriers matching byte write read →
      graph.co byte source (.event write) → ¬graph.rf byte source read

/-- All ELEVEN current memory fields are compared jointly on the same
rf/co/po/graph and protocol matching. The five cause-independent fields are
reused verbatim;this is not independent ISA certification of those fields. -/
structure AddressIndexedEnabledMemorySpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop where
  sources : graph.AddressIndexedReadSourceSpecification barriers matching
  values : graph.AddressIndexedValueAgreementSpecification barriers matching
  coherenceStructure : graph.toByteGraph.CoherenceStructure
  coherenceComparability : graph.toByteGraph.CoherenceComparability graph.po
  coherenceRaces : graph.AddressIndexedCoherenceRaceSpecification barriers matching
  coherence : graph.AddressIndexedCoherenceSpecification barriers matching
  singleCopy : graph.toByteGraph.SingleCopyAtomicity graph.po
  rmw : graph.toByteGraph.RMWAtomicity graph.po
  scPerLocation : graph.toByteGraph.SCPerLocation graph.po
  readBeforeWrite : graph.AddressIndexedReadBeforeWriteSpecification barriers matching
  writeBeforeRead : graph.AddressIndexedWriteBeforeReadSpecification barriers matching

def AddressIndexedMemoryAxiomsSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  graph.AddressIndexedNoMixedSizeRaceSpecification barriers matching →
    graph.AddressIndexedEnabledMemorySpecification barriers matching

end PTX.Model.ExecutionGraph
