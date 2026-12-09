import Common.Proof.Correspondence.OperationCausalitySpecification

namespace PTX.Model.ExecutionGraph

/-- Operation-address comparison predicates only. They never replace the
common runtime constraints or its original mixed-size applicability guard. -/
def AddressOperationRaceSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) : Prop :=
  graph.toByteGraph.VirtualConflictSpecification x y ∧
    ¬graph.OperationCausalitySpecification barriers matching x y ∧
    ¬graph.OperationCausalitySpecification barriers matching y x ∧
    ¬graph.toByteGraph.strong graph.po x y

def AddressOperationTaintSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (read : Nat) (byte : PhysicalByte) : Prop :=
  (∃ write value,graph.toByteGraph.writes write byte value ∧
    graph.AddressOperationRaceSpecification barriers matching read write ∧ graph.toByteGraph.uniformSize read write) ∨
  (∃ write other value otherValue,graph.toByteGraph.writes write byte value ∧
    graph.toByteGraph.writes other byte otherValue ∧ graph.AddressOperationRaceSpecification barriers matching write other ∧
    graph.toByteGraph.uniformSize write other)

def AddressReadSourceSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ read byte,graph.toByteGraph.readsByte read byte →
    ¬graph.AddressOperationTaintSpecification barriers matching read byte →
    ∃ source,graph.toByteGraph.sourceExists byte source ∧ graph.rf byte source read ∧
      ∀ other,graph.rf byte other read → other=source

def AddressValueAgreementSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ read byte source value,graph.toByteGraph.reads read byte value →
    ¬graph.AddressOperationTaintSpecification barriers matching read byte →
    graph.rf byte source read → graph.toByteGraph.sourceValue byte source value

def AddressCoherenceRaceSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ byte x y,graph.toByteGraph.conflictAt byte x y →
    graph.AddressOperationRaceSpecification barriers matching x y →
      ¬graph.co byte (.event x) (.event y) ∧ ¬graph.co byte (.event y) (.event x)

def AddressNoMixedSizeRaceSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching) : Prop :=
  ∀ x y,graph.AddressOperationRaceSpecification barriers matching x y → graph.toByteGraph.uniformSize x y

theorem projected_race_iff_address_operation_race
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) :
    graph.toByteGraph.OperationRaceSpecification graph.po (graph.wgmmaAwareCause barriers matching) x y ↔
      graph.AddressOperationRaceSpecification barriers matching x y := by
  have cause (a b : Nat):=graph.operation_causality_projection_iff valid wellFormed barriers matching a b
  simp only [ByteGraph.OperationRaceSpecification,AddressOperationRaceSpecification,cause]

theorem projected_taint_iff_address_operation_taint
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (read : Nat) (byte : PhysicalByte) :
    graph.toByteGraph.OperationTaintSpecification graph.po (graph.wgmmaAwareCause barriers matching) read byte ↔
      graph.AddressOperationTaintSpecification barriers matching read byte := by
  have race (x y : Nat):=graph.projected_race_iff_address_operation_race valid wellFormed barriers matching x y
  simp only [ByteGraph.OperationTaintSpecification,AddressOperationTaintSpecification,race]

theorem projected_read_value_coherence_iff_address_specifications
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    (graph.toByteGraph.OperationReadSourceSpecification graph.po (graph.wgmmaAwareCause barriers matching) ∧
      graph.toByteGraph.OperationValueAgreementSpecification graph.po (graph.wgmmaAwareCause barriers matching) ∧
      graph.toByteGraph.OperationCoherenceRaceSpecification graph.po (graph.wgmmaAwareCause barriers matching)) ↔
    (graph.AddressReadSourceSpecification barriers matching ∧
      graph.AddressValueAgreementSpecification barriers matching ∧
      graph.AddressCoherenceRaceSpecification barriers matching) := by
  have race (x y : Nat):=graph.projected_race_iff_address_operation_race valid wellFormed barriers matching x y
  have taint (read : Nat) (byte : PhysicalByte):=graph.projected_taint_iff_address_operation_taint
    valid wellFormed barriers matching read byte
  simp only [ByteGraph.OperationReadSourceSpecification,ByteGraph.OperationValueAgreementSpecification,
    ByteGraph.OperationCoherenceRaceSpecification,AddressReadSourceSpecification,
    AddressValueAgreementSpecification,AddressCoherenceRaceSpecification,taint,race]
  rfl

/-- One direction only. The reverse mixed-size implication is NOT silently
assumed,proved by this theorem,or substituted into the runtime model. -/
theorem noMixedSizeRace_implies_address_operation_guard
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (allocated : ∀ id operation access,graph.memory? id=some operation →
      (operation.read=some access ∨ operation.write=some access) → access.footprint.allocated graph.layout)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (original : graph.toByteGraph.noMixedSizeRace graph.po (graph.wgmmaAwareCause barriers matching))
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    graph.AddressNoMixedSizeRaceSpecification barriers matching := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph SymbolicByte := ⟨events,layout,initial,rf,co,sc,none⟩

  intro x y racing
  have projected:=(graph.projected_race_iff_address_operation_race valid wellFormed barriers matching x y).mpr racing
  exact graph.toByteGraph.noMixedSizeRace_implies_operation_guard (fixed:=rfl) graph.po _
    wellFormed allocated original x y projected

#print axioms projected_race_iff_address_operation_race
#print axioms projected_taint_iff_address_operation_taint
#print axioms projected_read_value_coherence_iff_address_specifications
#print axioms noMixedSizeRace_implies_address_operation_guard
end PTX.Model.ExecutionGraph
