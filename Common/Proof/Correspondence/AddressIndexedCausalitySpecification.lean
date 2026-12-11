import Common.Proof.Correspondence.ActualOperationCausalityCorrespondence

namespace PTX.Model.ExecutionGraph

/-- Preserve the PARTICULAR physical byte while stating all ordering guards
at actual virtual addresses. This is a comparison specification,not a new
runtime cause or candidate constraint. It invokes no byte-cause helper. -/
def AddressIndexedPreservedForBaseAndSyncSpecification (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (base synchronization : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) : Prop :=
  ∃ ax ay,graph.OperationAccesses x ax ∧ graph.OperationAccesses y ay ∧
    graph.layoutAt x ax=some byte ∧ graph.layoutAt y ay=some byte ∧
    graph.OperationPreservedRoute matching base ax ay x y synchronization

def AddressIndexedCausalityForBaseAndSyncSpecification (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (base synchronization : Rel Nat)
    (byte : PhysicalByte) (x y : Nat) : Prop :=
  graph.AddressIndexedPreservedForBaseAndSyncSpecification matching base synchronization byte x y ∨
    ∃ middle,graph.toByteGraph.Observation graph.po x middle ∧
      graph.AddressIndexedPreservedForBaseAndSyncSpecification matching base synchronization byte middle y

/-- The original single-launch expression is the default specialization of
one shared address-indexed formula, not a different comparison semantics. -/
def AddressIndexedPreservedSpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) : Prop :=
  graph.AddressIndexedPreservedForBaseAndSyncSpecification matching
    (graph.wgmmaAwareBaseCausality barriers matching) graph.completionSW byte x y

def AddressIndexedCausalitySpecification (graph : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) : Prop :=
  graph.AddressIndexedCausalityForBaseAndSyncSpecification matching
    (graph.wgmmaAwareBaseCausality barriers matching) graph.completionSW byte x y

theorem preserved_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) :
    graph.wgmmaAwareProxyPreserved barriers matching byte x y ↔
      graph.AddressIndexedPreservedSpecification barriers matching byte x y := by
  constructor
  · intro preserved
    obtain ⟨ax,ay,source,target,path⟩:=
      (graph.preserved_iff_operation_route valid wellFormed barriers matching byte x y).mp preserved
    exact ⟨ax,ay,source.2,target.2,source.1,target.1,path⟩
  · rintro ⟨ax,ay,source,target,mappedSource,mappedTarget,path⟩
    exact (graph.preserved_iff_operation_route valid wellFormed barriers matching byte x y).mpr
      ⟨ax,ay,⟨mappedSource,source⟩,⟨mappedTarget,target⟩,path⟩

/-- Pointwise two-way comparison keeps directional range coverage at the
queried byte. It does not generalize an edge to the whole operation pair. -/
theorem cause_iff_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (byte : PhysicalByte) (x y : Nat) :
    graph.wgmmaAwareCause barriers matching byte x y ↔
      graph.AddressIndexedCausalitySpecification barriers matching byte x y := by
  constructor
  · rintro (preserved | ⟨middle,observation,preserved⟩)
    · exact Or.inl ((graph.preserved_iff_address_indexed_specification valid wellFormed barriers matching byte x y).mp preserved)
    · exact Or.inr ⟨middle,observation,
        (graph.preserved_iff_address_indexed_specification valid wellFormed barriers matching byte middle y).mp preserved⟩
  · rintro (preserved | ⟨middle,observation,preserved⟩)
    · exact Or.inl ((graph.preserved_iff_address_indexed_specification valid wellFormed barriers matching byte x y).mpr preserved)
    · exact Or.inr ⟨middle,observation,
        (graph.preserved_iff_address_indexed_specification valid wellFormed barriers matching byte middle y).mpr preserved⟩

theorem cause_eq_address_indexed_specification
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) :
    graph.wgmmaAwareCause barriers matching=graph.AddressIndexedCausalitySpecification barriers matching := by
  funext byte x y
  exact propext (graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte x y)

/-- The earlier ANY-byte operation relation is exactly existential erasure
of this byte index. Erasure is not a proof that every conflicting byte
inherits the same edge,or that the projected mixed-size guard is equivalent. -/
theorem address_indexed_exists_iff_operation_causality
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (barriers : BarrierMatching) (matching : MBarrierMatching) (x y : Nat) :
    (∃ byte,graph.AddressIndexedCausalitySpecification barriers matching byte x y) ↔
      graph.OperationCausalitySpecification barriers matching x y := by
  constructor
  · rintro ⟨byte,ordered⟩
    exact (graph.operation_causality_projection_iff valid wellFormed barriers matching x y).mp
      ⟨byte,(graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte x y).mpr ordered⟩
  · intro ordered
    obtain ⟨byte,cause⟩:=(graph.operation_causality_projection_iff valid wellFormed barriers matching x y).mpr ordered
    exact ⟨byte,(graph.cause_iff_address_indexed_specification valid wellFormed barriers matching byte x y).mp cause⟩

#print axioms cause_iff_address_indexed_specification
#print axioms cause_eq_address_indexed_specification
#print axioms address_indexed_exists_iff_operation_causality
end PTX.Model.ExecutionGraph
