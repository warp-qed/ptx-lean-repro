import Common.Proof.Correspondence.CommunicationFacetSpecification
import Common.PTX.MemoryModel.Consistency

namespace PTX.Model
universe u
namespace ByteGraph
variable {Byte : Type u}

/-- A split-facet rendering of PTX8.9.2:strong RF goes from a real write
facet to a real read facet. Only one atomic RMW can forward its read facet
to its write facet. No po,co,fence or ordinary read/store transfer edge is
part of this relation. Atomic reductions retain their internal RMW read;
this is not a claim that red is a Table20 external READ/acquire anchor. -/
inductive ObservationFacetStep (graph : ByteGraph Byte) (po : Rel Nat) :
    Rel MemoryFacetVertex where
  | readsFrom (byte : PhysicalByte) (write read : Nat)
      (writing : ∃ value,graph.writes write byte value)
      (reading : graph.readsByte read byte)
      (strong : graph.strong po write read)
      (chosen : graph.rf byte (.event write) read) :
      ObservationFacetStep graph po ⟨write,.write⟩ ⟨read,.read⟩
  | atomicForward (id : Nat) (atomic : graph.rmw id) :
      ObservationFacetStep graph po ⟨id,.read⟩ ⟨id,.write⟩

/-- Unbounded finite paths on separate facets,not a transitive closure on
operation identities. In particular an ordinary read has no forwarding
edge merely because a store follows it in program order. -/
def FacetObservation (graph : ByteGraph Byte) (po : Rel Nat)
    (write read : Nat) : Prop :=
  Rel.TC (graph.ObservationFacetStep po) ⟨write,.write⟩ ⟨read,.read⟩

/-- The path alternates RF and internal RMW edges. A path ending at a
write facet must have just crossed a genuine RMW,not an arbitrary store. -/
theorem facet_path_from_write (graph : ByteGraph Byte) (po : Rel Nat)
    {first last : MemoryFacetVertex}
    (path : Rel.TC (graph.ObservationFacetStep po) first last)
    (startsAtWrite : first.facet=.write) :
    match last.facet with
    | .read => graph.Observation po first.operation last.operation
    | .write => graph.Observation po first.operation last.operation ∧
        graph.rmw last.operation := by
  induction path with
  | edge step =>
    cases step with
    | readsFrom byte write read _ _ strong chosen =>
      exact .direct strong ⟨byte,chosen⟩
    | atomicForward id atomic => cases startsAtWrite
  | tail previous step ih =>
    cases step with
    | readsFrom byte write read _ _ strong chosen =>
      exact .throughRMW (ih startsAtWrite).1 (ih startsAtWrite).2 (.direct strong ⟨byte,chosen⟩)
    | atomicForward id atomic =>
      exact ⟨ih startsAtWrite,atomic⟩

/-- Source endpoint typing is an existing unconditional public constraint.
No value equality,SC,untainted/noMixed assumption or new Kernel Pre is
needed for the split-facet correspondence. -/
theorem observation_iff_facet_path (graph : ByteGraph Byte) (po : Rel Nat)
    (readSources : ∀ byte source read,graph.rf byte source read →
      graph.readsByte read byte ∧ graph.sourceExists byte source)
    (write read : Nat) :
    graph.Observation po write read ↔ graph.FacetObservation po write read := by
  constructor
  · intro observation
    induction observation with
    | direct strong chosen =>
      obtain ⟨byte,chosen⟩ := chosen
      have endpoints := readSources byte _ _ chosen
      exact .edge (.readsFrom byte _ _ endpoints.2 endpoints.1 strong chosen)
    | throughRMW before atomic after leftIH rightIH =>
      exact Rel.tc_trans leftIH
        (Rel.tc_trans (.edge (.atomicForward _ atomic)) rightIH)
  · intro path
    exact graph.facet_path_from_write po path rfl

/-- With no RMW anywhere,Observation is just direct strong RF. This rules
out silently using generic transitivity,po or ordinary data dependencies
as an intermediate atomic transfer. -/
theorem observation_iff_direct_of_no_rmw (graph : ByteGraph Byte) (po : Rel Nat)
    (noAtomic : ∀ id,¬graph.rmw id) (write read : Nat) :
    graph.Observation po write read ↔
      graph.strong po write read ∧ ∃ byte,graph.rf byte (.event write) read := by
  constructor
  · intro observation
    cases observation with
    | direct strong chosen => exact ⟨strong,chosen⟩
    | throughRMW before atomic after => exact False.elim (noAtomic _ atomic)
  · rintro ⟨strong,chosen⟩
    exact .direct strong chosen

#print axioms facet_path_from_write
#print axioms observation_iff_facet_path
#print axioms observation_iff_direct_of_no_rmw
end ByteGraph

namespace ExecutionGraph
variable {Byte : Type u}

/-- The existing ordinary/async patterns and the two synchronization
anchors are held fixed. Only their intervening Observation is expressed
as an independently typed split-facet path. -/
def FacetAcquireReleaseSW (graph : ExecutionGraph Byte)
    (matching : MBarrierMatching) (first last : Nat) : Prop :=
  ∃ write read,
    (graph.ordinaryReleasePattern first write ∨ graph.asyncReleasePattern first write) ∧
    (graph.ordinaryAcquirePattern read last ∨ graph.asyncAcquirePattern matching read last) ∧
    graph.toByteGraph.FacetObservation graph.po write read ∧ graph.strong first last

theorem copy_aware_sw_iff_facet_path (graph : ExecutionGraph Byte)
    (matching : MBarrierMatching) (endpoints : graph.rfEndpoints) (first last : Nat) :
    graph.copyAwareAcquireReleaseSW matching first last ↔
      graph.FacetAcquireReleaseSW matching first last := by
  unfold copyAwareAcquireReleaseSW FacetAcquireReleaseSW
  simp only [graph.toByteGraph.observation_iff_facet_path graph.po endpoints]

#print axioms copy_aware_sw_iff_facet_path
end ExecutionGraph

theorem CandidateConstraints.observation_facet_correspondence
    {kernel : KernelLaunch} {execution : ObservedExecution kernel}
    {witness : ConsistencyWitness} (accepted : CandidateConstraints execution witness)
    (write read : Nat) :
    (witness.graph execution).toByteGraph.Observation
      (witness.graph execution).po write read ↔
      (witness.graph execution).toByteGraph.FacetObservation
        (witness.graph execution).po write read :=
  (witness.graph execution).toByteGraph.observation_iff_facet_path
    (witness.graph execution).po accepted.readsFromEndpoints write read

/-- The sameaccepted witness supplies both RF and allexisting matching.
The correspondence has no global mixed-size-race applicability guard;
the underlying read-value/memory-axiom guards are unchanged. -/
theorem Consistent.observation_facet_correspondence
    {kernel : KernelLaunch} {execution : ObservedExecution kernel}
    (consistent : Consistent execution) :
    ∃ witness : ConsistencyWitness,CandidateConstraints execution witness ∧
      (∀ write read,
        ((witness.graph execution).toByteGraph.Observation
          (witness.graph execution).po write read ↔
          (witness.graph execution).toByteGraph.FacetObservation
            (witness.graph execution).po write read)) ∧
      (∀ first last,
        ((witness.graph execution).copyAwareAcquireReleaseSW witness.mbarriers first last ↔
          (witness.graph execution).FacetAcquireReleaseSW witness.mbarriers first last)) := by
  obtain ⟨witness,accepted⟩ := consistent.witness
  exact ⟨witness,accepted,
    fun write read => accepted.observation_facet_correspondence write read,
    fun first last => (witness.graph execution).copy_aware_sw_iff_facet_path
      witness.mbarriers accepted.readsFromEndpoints first last⟩

#print axioms CandidateConstraints.observation_facet_correspondence
#print axioms Consistent.observation_facet_correspondence
end PTX.Model
