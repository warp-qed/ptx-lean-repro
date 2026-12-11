import Tests.Execution.TensorMapHistory.ArbitraryControlObjectProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem control_event_of_lookup (graph : ExecutionGraph SymbolicByte)
    (id : Nat) (record : MBarrierRecord) (found : graph.mbarrier? id=some record) :
    ∃ event,graph.event? id=some event ∧ event.kind=.mbarrier record := by
  cases lookup : graph.event? id with
  | none=>simp [ExecutionGraph.mbarrier?,lookup] at found
  | some event=>
    cases kind : event.kind <;> simp [ExecutionGraph.mbarrier?,lookup,kind] at found
    case mbarrier actual=>
      subst record
      exact ⟨event,rfl,kind⟩

/-- All entries of the ORIGINAL matching history refer to the SAME actual
unknown-map source control inventory and retain their actual layout and apply
transition. No serialization order,phase choice or16B completion is assumed. -/
theorem accepted_control_history_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    ∃ map rounds,map.valid ∧
      mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds ∧
      ∀ object index id,ExecutionGraph.mbarrierPosition witness.mbarriers object index id →
        object=⟨6,128⟩ ∧ ∃ event record,(witness.graph (.stream trace memoryPlan)).event? id=some event ∧
          event.kind=.mbarrier record ∧ event∈consumerControlSourceEvents map rounds ∧
          (witness.graph (.stream trace memoryPlan)).layoutAt id record.address=some object ∧
          (witness.mbarriers.state object index).apply (witness.mbarriers.selectedPhase id) record.operation=
            .ok (witness.mbarriers.state object (index+1)) := by
  obtain ⟨map,rounds,valid,projected⟩:=complete_trace_control_source profile trace complete witness
  refine ⟨map,rounds,valid,projected,?_⟩
  intro object index id position
  obtain ⟨record,found,layout,_⟩:=constraints.mbarriers.entries object index id position
  obtain ⟨event,lookup,kind⟩:=control_event_of_lookup _ id record found
  have member : event∈mbarrierEvents (witness.graph (.stream trace memoryPlan)).events :=
    (mem_mbarrierEvents _ event).mpr ⟨List.mem_of_getElem? lookup,record,kind⟩
  rw [projected] at member
  have address:=consumer_control_source_address map rounds event record member kind
  have mapped:=layout
  rw [address] at mapped
  exact ⟨arbitrary_barrier_object profile trace witness id object mapped,event,record,lookup,kind,member,layout,
    constraints.mbarriers.transition object index id record position found⟩

/-- One original Consistent witness supplies all source entries and actual
protocol transitions for every opaque object/index in the complete history. -/
theorem consistent_control_history_source (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace memoryPlan)) :
    ∃ witness,CandidateConstraints (.stream trace memoryPlan) witness ∧
      ∃ map rounds,map.valid ∧
        mbarrierEvents (witness.graph (.stream trace memoryPlan)).events=consumerControlSourceEvents map rounds ∧
        ∀ object index id,ExecutionGraph.mbarrierPosition witness.mbarriers object index id →
          object=⟨6,128⟩ ∧ ∃ event record,(witness.graph (.stream trace memoryPlan)).event? id=some event ∧
            event.kind=.mbarrier record ∧ event∈consumerControlSourceEvents map rounds ∧
            (witness.graph (.stream trace memoryPlan)).layoutAt id record.address=some object ∧
            (witness.mbarriers.state object index).apply (witness.mbarriers.selectedPhase id) record.operation=
              .ok (witness.mbarriers.state object (index+1)) := by
  obtain ⟨witness,constraints⟩:=consistent.2
  exact ⟨witness,constraints,accepted_control_history_source profile trace complete witness constraints⟩

#print axioms accepted_control_history_source
#print axioms consistent_control_history_source
end PTX.Model.Tests.TensorMapHistory
