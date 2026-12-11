import Tests.Execution.TensorMapHistory.ArbitraryControlSerializationProof
import Common.Proof.Execution.Collectives.MBarrierTraceStutterRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The location of a real source event in the ORIGINAL object's history. -/
structure ActualControlAnchor (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (event : Event SymbolicByte) where
  id : Nat
  index : Nat
  lookup : graph.event? id=some event
  position : ExecutionGraph.mbarrierPosition matching ⟨6,128⟩ index id

structure ActualControlAnchors (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (map : TensorMap2D) (rounds : Nat) where
  initialized : ActualControlAnchor graph matching (controlEvent 3 .relaxed (.initialize .v0 1))
  arrival : ActualControlAnchor graph matching (controlEvent 5 .release (.update (.arrive 1 false 16 false) none))
  completion : ActualControlAnchor graph matching (consumerUnknownCompletion map)
  waited : ActualControlAnchor graph matching (controlEvent (7+2*rounds) .acquire (.wait ⟨.primary,.parity 0,true,none⟩))
  invalidation : ActualControlAnchor graph matching (controlEvent (11+2*rounds) .relaxed .invalidate)

theorem ActualControlAnchor.record (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (event : Event SymbolicByte)
    (anchor : ActualControlAnchor graph matching event) (record : MBarrierRecord)
    (kind : event.kind=.mbarrier record) : graph.mbarrier? anchor.id=some record := by
  simp only [ExecutionGraph.mbarrier?,anchor.lookup,kind]

/-- Existence comes from the original matching's exact source permutation,
not from selecting a new matching/order or assuming a completion phase. -/
theorem accepted_actual_control_anchors (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    ∃ map rounds,map.valid ∧
      mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds ∧
      Nonempty (ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds) := by
  classical
  obtain ⟨map,rounds,valid,projected,permutation,_⟩:=accepted_control_serialization_source profile trace complete witness constraints
  have anchor (event : Event SymbolicByte) (member : event∈consumerControlSourceEvents map rounds) :
      Nonempty (ActualControlAnchor (witness.graph (.stream trace memoryPlan)) witness.mbarriers event) := by
    have serialized:=permutation.mem_iff.mpr member
    obtain ⟨id,here,lookup⟩:=List.mem_filterMap.mp serialized
    obtain ⟨index,position⟩:=List.mem_iff_getElem?.mp here
    exact ⟨⟨id,index,lookup,position⟩⟩
  refine ⟨map,rounds,valid,projected,⟨{ initialized:=?_,arrival:=?_,completion:=?_,waited:=?_,invalidation:=?_ }⟩⟩
  all_goals exact Classical.choice (anchor _ (by simp [consumerControlSourceEvents]))

/-- Ordinary source controls keep their original program-order positions in
the actual object serialization. The async completion position is left free. -/
theorem ActualControlAnchors.program_index_chain (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (map : TensorMap2D) (rounds : Nat)
    (anchors : ActualControlAnchors graph matching map rounds)
    (rules : graph.MBarrierProtocol matching) :
    anchors.initialized.index<anchors.arrival.index ∧ anchors.arrival.index<anchors.waited.index ∧
      anchors.waited.index<anchors.invalidation.index := by
  have order (first last : Nat) (leftEvent rightEvent : Event SymbolicByte)
      (left : ActualControlAnchor graph matching leftEvent)
      (right : ActualControlAnchor graph matching rightEvent)
      (leftPoint : leftEvent.origin=.program ⟨thread 1,first,0,0⟩)
      (rightPoint : rightEvent.origin=.program ⟨thread 1,last,0,0⟩) (before : first<last) :
      left.index<right.index := by
    apply rules.programOrder ⟨6,128⟩ left.index right.index left.id right.id left.position right.position
    refine ⟨⟨thread 1,first,0,0⟩,⟨thread 1,last,0,0⟩,?_,?_,⟨rfl,Or.inl before⟩⟩
    · simp only [ExecutionGraph.programPoint,left.lookup,Option.bind_some,Event.programPoint,leftPoint,EventOrigin.programPoint]
    · simp only [ExecutionGraph.programPoint,right.lookup,Option.bind_some,Event.programPoint,rightPoint,EventOrigin.programPoint]
  exact ⟨order 3 5 _ _ anchors.initialized anchors.arrival rfl rfl (by decide),
    order 5 (7+2*rounds) _ _ anchors.arrival anchors.waited rfl rfl (by omega),
    order (7+2*rounds) (11+2*rounds) _ _ anchors.waited anchors.invalidation rfl rfl (by omega)⟩

#print axioms accepted_actual_control_anchors
#print axioms ActualControlAnchors.program_index_chain
theorem ActualControlAnchor.event_eq_of_index_eq (graph : ExecutionGraph SymbolicByte)
    (matching : MBarrierMatching) (leftEvent rightEvent : Event SymbolicByte)
    (left : ActualControlAnchor graph matching leftEvent) (right : ActualControlAnchor graph matching rightEvent)
    (equal : left.index=right.index) : leftEvent=rightEvent := by
  have position:=left.position
  rw [equal] at position
  have ids:=Option.some.inj (position.symm.trans right.position)
  have lookup:=left.lookup
  rw [ids] at lookup
  exact Option.some.inj (lookup.symm.trans right.lookup)

#print axioms ActualControlAnchor.event_eq_of_index_eq
end PTX.Model.Tests.TensorMapHistory
