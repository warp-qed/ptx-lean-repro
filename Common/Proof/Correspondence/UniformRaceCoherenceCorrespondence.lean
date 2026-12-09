import Common.Proof.Relations.UniformCauseTransferRules

namespace PTX.Model.ByteGraph
variable {Byte : Type}

theorem uniformSize_reversed (graph : ByteGraph Byte) (x y : Nat)
    (uniform : graph.uniformSize x y) : graph.uniformSize y x := by
  intro last first destination source lastFound firstFound destinationFacet sourceFacet
  have same:=uniform first last source destination firstFound lastFound sourceFacet destinationFacet
  exact ⟨same.1.symm,same.2.1.symm,same.2.2.symm⟩

theorem conflictAt_reversed (graph : ByteGraph Byte) (byte : PhysicalByte) (x y : Nat)
    (conflict : graph.conflictAt byte x y) : graph.conflictAt byte y x := by
  obtain ⟨different,overlap,facets⟩:=conflict
  have swappedOverlap : graph.virtualOverlap y x := by
    obtain ⟨first,last,source,destination,firstFound,lastFound,sourceFacet,destinationFacet,
      address,insideSource,insideDestination⟩:=overlap
    exact ⟨last,first,destination,source,lastFound,firstFound,destinationFacet,sourceFacet,
      address,insideDestination,insideSource⟩
  refine ⟨Ne.symm different,swappedOverlap,?_⟩
  rcases facets with ⟨writing,(reading | otherWrite)⟩ | ⟨reading,writing⟩
  · exact Or.inr ⟨reading,writing⟩
  · exact Or.inl ⟨otherWrite,Or.inr writing⟩
  · exact Or.inl ⟨writing,Or.inl reading⟩

/-- Comparison of the SAME co against the explicit operation-race
projection. This is not a new runtime axiom or consistency predicate. -/
def OperationCoherenceRaceSpecification (graph : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ byte x y,graph.conflictAt byte x y →
    graph.OperationRaceSpecification po cause x y →
      ¬graph.co byte (.event x) (.event y) ∧ ¬graph.co byte (.event y) (.event x)

def OperationReadSourceSpecification (graph : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ read byte,graph.readsByte read byte → ¬graph.OperationTaintSpecification po cause read byte →
    ∃ source,graph.sourceExists byte source ∧ graph.rf byte source read ∧
      ∀ other,graph.rf byte other read → other=source

def OperationValueAgreementSpecification (graph : ByteGraph Byte) (po : Rel Nat)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ read byte source value,graph.reads read byte value →
    ¬graph.OperationTaintSpecification po cause read byte → graph.rf byte source read →
      graph.sourceValue byte source value

end PTX.Model.ByteGraph

namespace PTX.Model.ExecutionGraph

/-- This is a proof-side semantic shape obligation,not a Kernel Pre or
new graph filter. Until derived for a class of actual executions,it must
not be silently assumed when claiming full race/taint correspondence. -/
def UniformConflictsAvoidTensorMap (graph : ExecutionGraph SymbolicByte) : Prop :=
  ∀ x y,graph.toByteGraph.uniformSize x y → graph.toByteGraph.conflict x y →
    ¬graph.memoryProxy x .tensormap ∧ ¬graph.memoryProxy y .tensormap

theorem uniform_conflicts_avoid_tensormap_of_generic
    (graph : ExecutionGraph SymbolicByte)
    (generic : ∀ id operation,graph.memory? id=some operation → operation.attributes.proxy=.generic) :
    graph.UniformConflictsAvoidTensorMap := by
  intro x y uniform conflict
  have excludes (id : Nat) : ¬graph.memoryProxy id .tensormap := by
    rintro ⟨operation,found,proxy⟩
    have same:=(generic id operation found).symm.trans proxy
    cases same
  exact ⟨excludes x,excludes y⟩

theorem uniform_dataRace_iff_operation_race_with_completions
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (allocated : ∀ id operation access,graph.memory? id=some operation →
      (operation.read=some access ∨ operation.write=some access) → access.footprint.allocated graph.layout)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (x y : Nat) (uniform : graph.toByteGraph.uniformSize x y)
    (notTensorX : ¬graph.memoryProxy x .tensormap)
    (notTensorY : ¬graph.memoryProxy y .tensormap)
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    graph.toByteGraph.dataRace graph.po (graph.wgmmaAwareCause barriers mbarriers) x y ↔
      graph.toByteGraph.OperationRaceSpecification graph.po
        (graph.wgmmaAwareCause barriers mbarriers) x y := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph SymbolicByte := ⟨events,layout,initial,rf,co,sc,none⟩

  apply graph.toByteGraph.dataRace_iff_operation_race_of_uniform_cause (fixed:=rfl) graph.po _
    x y (fun id op _ found=>wellFormed id op found)
    (fun id op access _ found facet=>allocated id op access found facet)
  intro byte conflict
  constructor
  · exact graph.uniform_cause_transfer_without_tensormap_destination valid wellFormed
      barriers mbarriers x y uniform notTensorY byte conflict
  · exact graph.uniform_cause_transfer_without_tensormap_destination valid wellFormed
      barriers mbarriers y x (graph.toByteGraph.uniformSize_reversed x y uniform)
      notTensorX byte (graph.toByteGraph.conflictAt_reversed byte x y conflict)

theorem tainted_iff_operation_taint_with_completions
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (allocated : ∀ id operation access,graph.memory? id=some operation →
      (operation.read=some access ∨ operation.write=some access) → access.footprint.allocated graph.layout)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (shape : graph.UniformConflictsAvoidTensorMap) (read : Nat) (byte : PhysicalByte)
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    graph.toByteGraph.tainted graph.po (graph.wgmmaAwareCause barriers mbarriers) read byte ↔
      graph.toByteGraph.OperationTaintSpecification graph.po
        (graph.wgmmaAwareCause barriers mbarriers) read byte := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph SymbolicByte := ⟨events,layout,initial,rf,co,sc,none⟩

  have race (x y : Nat) (uniform : graph.toByteGraph.uniformSize x y)
      (racing : graph.toByteGraph.dataRace graph.po (graph.wgmmaAwareCause barriers mbarriers) x y) :
      graph.toByteGraph.OperationRaceSpecification graph.po
        (graph.wgmmaAwareCause barriers mbarriers) x y := by
    have conflict : graph.toByteGraph.conflict x y:=
      ⟨racing.choose,racing.choose_spec.1⟩
    have proxies:=shape x y uniform conflict
    exact (graph.uniform_dataRace_iff_operation_race_with_completions valid wellFormed allocated
      barriers mbarriers x y uniform proxies.1 proxies.2).mp racing
  constructor
  · rintro (⟨write,value,writing,racing,uniform⟩ |
      ⟨write,other,value,otherValue,writing,otherWriting,racing,uniform⟩)
    · exact Or.inl ⟨write,value,writing,race read write uniform racing,uniform⟩
    · exact Or.inr ⟨write,other,value,otherValue,writing,otherWriting,
        race write other uniform racing,uniform⟩
  · exact graph.toByteGraph.operation_taint_implies_tainted graph.po _ wellFormed allocated read byte

/-- Joint comparison retains the SAME co and the original global
noMixedSizeRace guard. Coherence-race exclusion is audited along with
taint/source/value;one-way taint inclusion alone is not used as evidence.
This does not yet identify an independent ISA causality relation with
ByteUnionCause or prove equivalence of the projected mixed-size guard. -/
theorem read_value_coherence_race_iff_with_completions
    (graph : ExecutionGraph SymbolicByte)
    (valid : MachineState.ProxyFenceEventsValid graph.events)
    (wellFormed : ∀ id operation,graph.memory? id=some operation → operation.wellFormed)
    (allocated : ∀ id operation access,graph.memory? id=some operation →
      (operation.read=some access ∨ operation.write=some access) → access.footprint.allocated graph.layout)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (shape : graph.UniformConflictsAvoidTensorMap)
    (applicable : graph.toByteGraph.noMixedSizeRace graph.po (graph.wgmmaAwareCause barriers mbarriers))
    (fixed : graph.eventLayouts=none := by first | assumption | rfl) :
    (graph.toByteGraph.ReadSourceLaw graph.po (graph.wgmmaAwareCause barriers mbarriers) ∧
      graph.toByteGraph.ValueAgreement graph.po (graph.wgmmaAwareCause barriers mbarriers) ∧
      graph.toByteGraph.CoherenceRaceFreedom graph.po (graph.wgmmaAwareCause barriers mbarriers)) ↔
    (graph.toByteGraph.OperationReadSourceSpecification graph.po (graph.wgmmaAwareCause barriers mbarriers) ∧
      graph.toByteGraph.OperationValueAgreementSpecification graph.po (graph.wgmmaAwareCause barriers mbarriers) ∧
      graph.toByteGraph.OperationCoherenceRaceSpecification graph.po (graph.wgmmaAwareCause barriers mbarriers)) := by
  rcases graph with ⟨events,layout,initial,rf,co,sc,contexts⟩
  cases fixed
  let graph : ExecutionGraph SymbolicByte := ⟨events,layout,initial,rf,co,sc,none⟩

  have taint:=graph.tainted_iff_operation_taint_with_completions
    valid wellFormed allocated barriers mbarriers shape
  have sourceIff :
      graph.toByteGraph.ReadSourceLaw graph.po (graph.wgmmaAwareCause barriers mbarriers) ↔
      graph.toByteGraph.OperationReadSourceSpecification graph.po
        (graph.wgmmaAwareCause barriers mbarriers) := by
    simp only [ByteGraph.ReadSourceLaw,ByteGraph.OperationReadSourceSpecification,taint]
  have valueIff :
      graph.toByteGraph.ValueAgreement graph.po (graph.wgmmaAwareCause barriers mbarriers) ↔
      graph.toByteGraph.OperationValueAgreementSpecification graph.po
        (graph.wgmmaAwareCause barriers mbarriers) := by
    simp only [ByteGraph.ValueAgreement,ByteGraph.OperationValueAgreementSpecification,taint]
  have coherenceIff :
      graph.toByteGraph.CoherenceRaceFreedom graph.po (graph.wgmmaAwareCause barriers mbarriers) ↔
      graph.toByteGraph.OperationCoherenceRaceSpecification graph.po
        (graph.wgmmaAwareCause barriers mbarriers) := by
    constructor
    · intro coherent byte x y conflict racing
      exact coherent byte x y
        ⟨conflict,fun cause=>racing.2.1 ⟨byte,cause⟩,
          fun cause=>racing.2.2.1 ⟨byte,cause⟩,racing.2.2.2⟩
    · intro coherent byte x y racing
      have uniform:=applicable x y ⟨byte,racing⟩
      have proxies:=shape x y uniform ⟨byte,racing.1⟩
      have compared:=(graph.uniform_dataRace_iff_operation_race_with_completions valid wellFormed
        allocated barriers mbarriers x y uniform proxies.1 proxies.2).mp ⟨byte,racing⟩
      exact coherent byte x y racing.1 compared
  exact and_congr sourceIff (and_congr valueIff coherenceIff)

#print axioms uniform_dataRace_iff_operation_race_with_completions
#print axioms tainted_iff_operation_taint_with_completions
#print axioms read_value_coherence_race_iff_with_completions
end PTX.Model.ExecutionGraph


namespace PTX.Model

/-- The SAME accepted candidate supplies sources,values and co-race law under
the SAME original applicability guard. Shape is a remaining derived-shape
obligation for general kernels,not an added CandidateConstraint or Pre. -/
theorem CandidateConstraints.operation_read_value_coherence
    {kernel : KernelLaunch} {execution : ObservedExecution kernel} {witness : ConsistencyWitness}
    (accepted : CandidateConstraints execution witness)
    (shape : (witness.graph execution).UniformConflictsAvoidTensorMap)
    (applicable : (witness.graph execution).toByteGraph.noMixedSizeRace
      (witness.graph execution).po (witness.cause execution)) :
    (witness.graph execution).toByteGraph.OperationReadSourceSpecification
      (witness.graph execution).po (witness.cause execution) ∧
    (witness.graph execution).toByteGraph.OperationValueAgreementSpecification
      (witness.graph execution).po (witness.cause execution) ∧
    (witness.graph execution).toByteGraph.OperationCoherenceRaceSpecification
      (witness.graph execution).po (witness.cause execution) := by
  have laws:=accepted.enabled_memory_laws applicable
  apply ((witness.graph execution).read_value_coherence_race_iff_with_completions
    execution.events_proxy_fence_validity
    (fun id operation found=>(execution.graph_memory_ready witness.rf witness.co witness.sc id operation found).1)
    (fun id operation access found facet=>
      (execution.graph_memory_ready witness.rf witness.co witness.sc id operation found).2 access facet)
    witness.barriers witness.mbarriers shape applicable).mp
  exact ⟨laws.sources,laws.values,laws.coherenceRaces⟩

#print axioms CandidateConstraints.operation_read_value_coherence
end PTX.Model
