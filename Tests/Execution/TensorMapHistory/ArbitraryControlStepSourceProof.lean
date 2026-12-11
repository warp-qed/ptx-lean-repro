import Tests.Execution.TensorMapHistory.ArbitraryControlAnchorsProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Every actual non-wait entry is one of the four real control anchors.
Matching positions,not source enumeration,identify each update. -/
theorem actual_control_entry_cases (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds)
    (index id : Nat) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition witness.mbarriers ⟨6,128⟩ index id)
    (found : (witness.graph (.stream trace memoryPlan)).mbarrier? id=some record) :
    (index=anchors.initialized.index ∧ record.operation=.initialize .v0 1) ∨
    (index=anchors.arrival.index ∧ record.operation=.update (.arrive 1 false 16 false) none) ∨
    (index=anchors.completion.index ∧ record.operation=.update (.completeTx map.transferBytes) none) ∨
    (index=anchors.invalidation.index ∧ record.operation=.invalidate) ∨
    ∃ wait,record.operation=.wait wait := by
  have eventData : ∃ event,(witness.graph (.stream trace memoryPlan)).event? id=some event ∧ event.kind=.mbarrier record := by
    cases lookup : (witness.graph (.stream trace memoryPlan)).event? id with
    | none=>simp [ExecutionGraph.mbarrier?,lookup] at found
    | some event=>
      cases kind : event.kind <;> simp [ExecutionGraph.mbarrier?,lookup,kind] at found
      case mbarrier actual=>subst record;exact ⟨event,rfl,kind⟩
  obtain ⟨event,lookup,kind⟩:=eventData
  have member : event∈consumerControlSourceEvents map rounds := by
    rw [←projected]
    exact (mem_mbarrierEvents _ event).mpr ⟨List.mem_of_getElem? lookup,record,kind⟩
  have anchorIndex (expected : Event SymbolicByte)
      (anchor : ActualControlAnchor (witness.graph (.stream trace memoryPlan)) witness.mbarriers expected)
      (same : event=expected) : index=anchor.index := by
    subst event
    have ids:=complete_trace_control_event_unique profile trace complete witness id anchor.id expected record lookup anchor.lookup kind
    subst id
    exact ExecutionGraph.MBarrierProtocol.position_index_unique _ _ constraints.mbarriers ⟨6,128⟩ index anchor.index anchor.id position anchor.position
  simp only [consumerControlSourceEvents,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with ((init | arrive | completeTx) | polls) | (waited | invalid)
  · exact Or.inl ⟨anchorIndex _ anchors.initialized init,by subst event;cases kind;rfl⟩
  · exact Or.inr (Or.inl ⟨anchorIndex _ anchors.arrival arrive,by subst event;cases kind;rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨anchorIndex _ anchors.completion completeTx,by subst event;cases kind;rfl⟩))
  · obtain ⟨n,_,rfl⟩:=List.mem_map.mp polls
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,by cases kind;rfl⟩)))
  · subst event
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_,by cases kind;rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨anchorIndex _ anchors.invalidation invalid,by subst event;cases kind;rfl⟩)))

/-- Initialization is the first ACTUAL object transition. No control may
silently execute on an invented preinitialized state. -/
theorem actual_control_initial_index_zero (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (map : TensorMap2D) (rounds : Nat)
    (projected : mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds)
    (anchors : ActualControlAnchors (witness.graph (.stream trace memoryPlan)) witness.mbarriers map rounds) :
    anchors.initialized.index=0 := by
  have bound:=(List.getElem?_eq_some_iff.mp anchors.initialized.position).1
  have nonempty : 0<(witness.mbarriers.history ⟨6,128⟩).length:=by omega
  let id:=(witness.mbarriers.history ⟨6,128⟩)[0]'nonempty
  have position : ExecutionGraph.mbarrierPosition witness.mbarriers ⟨6,128⟩ 0 id:=List.getElem?_eq_getElem nonempty
  obtain ⟨record,found,_,_⟩:=constraints.mbarriers.entries ⟨6,128⟩ 0 id position
  have transition:=constraints.mbarriers.transition ⟨6,128⟩ 0 id record position found
  rw [constraints.mbarriers.initial] at transition
  rcases actual_control_entry_cases profile trace complete witness constraints map rounds projected anchors 0 id record position found with
    ⟨equal,operation⟩ | ⟨_,operation⟩ | ⟨_,operation⟩ | ⟨_,operation⟩ | ⟨wait,operation⟩
  · exact equal.symm
  all_goals rw [operation] at transition
  all_goals simp [MBarrierLife.initial,MBarrierLife.apply,throw,throwThe] at transition

#print axioms actual_control_entry_cases
#print axioms actual_control_initial_index_zero
end PTX.Model.Tests.TensorMapHistory
