import Tests.Execution.TensorMapHistory.ArbitraryLayoutSourceProof
import Common.Proof.Execution.State.TensorMapReplaceFacetRules
import Tests.Execution.TensorMapHistory.PublicationEventProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Real old-object read and updated-object write in EVERY complete trace,
with their own actual stage0 address interpretation. Old fields stay unknown. -/
theorem complete_trace_producer_facets (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) :
    ∃ old,(witness.graph (.stream trace memoryPlan)).event? 4=
      some ⟨.program ⟨thread 0,3,0,0⟩,.memory ((replacement old).readOperation (thread 0))⟩ ∧
      (witness.graph (.stream trace memoryPlan)).event? 5=
      some ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ ∧
      (witness.graph (.stream trace memoryPlan)).layoutAt 4=memoryPlan.layout trace 0 (memory 0).layout ∧
      (witness.graph (.stream trace memoryPlan)).layoutAt 5=memoryPlan.layout trace 0 (memory 0).layout := by
  cases trace with
  | cons producer tail=>
    obtain ⟨old,_,_,same⟩:=completed_producer_candidate_source profile _ producer.execution complete.1
    have normal : producer.execution.events=(producerReleased old).events++
        [⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩] := same.trans (producer_unknown_candidate_events profile _ old)
    have reading : producer.events[4]?=some
        ⟨.program ⟨thread 0,3,0,0⟩,.memory ((replacement old).readOperation (thread 0))⟩ := by
      change ([_]++producer.execution.events++[_]++producer.observerEvents)[4]?=_
      rw [normal];rfl
    have writing : producer.events[5]?=some
        ⟨.program ⟨thread 0,3,1,1⟩,.memory ((replacement old).writeOperation (thread 0))⟩ := by
      change ([_]++producer.execution.events++[_]++producer.observerEvents)[5]?=_
      rw [normal];rfl
    have atRead:=(List.getElem?_eq_some_iff.mp reading).1
    have atWrite:=(List.getElem?_eq_some_iff.mp writing).1
    refine ⟨old,?_,?_,?_,?_⟩
    · change (SequentialTrace.cons producer tail).events[4]?=_
      simpa only [SequentialTrace.events_cons,List.getElem?_append,ite_eq_left atRead] using reading
    · change (SequentialTrace.cons producer tail).events[5]?=_
      simpa only [SequentialTrace.events_cons,List.getElem?_append,ite_eq_left atWrite] using writing
    · exact memoryPlan.graph_layoutAt _ witness.rf witness.co witness.sc 4 _
        (SequentialTrace.locate_head producer tail ⟨4,atRead⟩)
    · exact memoryPlan.graph_layoutAt _ witness.rf witness.co witness.sc 5 _
        (SequentialTrace.locate_head producer tail ⟨5,atWrite⟩)

/-- The two weak whole-object facets are morally strong relative to each
other through actual internal po,matching proxy and complete footprint. -/
theorem complete_trace_producer_facets_strong (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.strong
      (witness.graph (.stream trace memoryPlan)).po 4 5 := by
  obtain ⟨old,reading,writing,_⟩:=complete_trace_producer_facets profile trace complete witness
  have order:=(replacement_facets_program_order _ (replacement old) (thread 0) 3 4 5 reading writing).1
  refine ⟨(replacement old).readOperation (thread 0),(replacement old).writeOperation (thread 0),?_,?_,
    Or.inl order,rfl,?_⟩
  · simp only [ExecutionGraph.toByteGraph,ExecutionGraph.memory?,reading,Option.bind_some,Event.memory?]
  · simp only [ExecutionGraph.toByteGraph,ExecutionGraph.memory?,writing,Option.bind_some,Event.memory?]
  · intro first last source destination
    simp only [TensorMapReplaceData.readOperation,TensorMapReplaceData.writeOperation,
      Option.some.injEq,reduceCtorEq,or_false,false_or] at source destination
    subst first;subst last
    exact ⟨rfl,rfl,rfl⟩

#print axioms complete_trace_producer_facets
#print axioms complete_trace_producer_facets_strong
theorem complete_trace_producer_release (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) :
    (witness.graph (.stream trace memoryPlan)).event? 6=some releaseEvent ∧
      (witness.graph (.stream trace memoryPlan)).event? 7=some ⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩ ∧
      (witness.graph (.stream trace memoryPlan)).event? 8=some ⟨.boundary (geometry 0).launch,.boundary .kernelEnd⟩ := by
  cases trace with
  | cons producer tail=>
    obtain ⟨old,_,_,same⟩:=completed_producer_candidate_source profile _ producer.execution complete.1
    have normal : producer.execution.events=(producerReleased old).events++
        [⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩] := same.trans (producer_unknown_candidate_events profile _ old)
    have lift (id : Nat) (event : Event SymbolicByte) (actual : producer.events[id]?=some event) :
        (witness.graph (.stream (SequentialTrace.cons producer tail) memoryPlan)).event? id=some event := by
      have bound:=(List.getElem?_eq_some_iff.mp actual).1
      change (SequentialTrace.cons producer tail).events[id]?=_
      simpa only [SequentialTrace.events_cons,List.getElem?_append,ite_eq_left bound] using actual
    refine ⟨lift 6 _ ?_,lift 7 _ ?_,lift 8 _ ?_⟩
    all_goals change ([_]++producer.execution.events++[_]++producer.observerEvents)[_]?=_;rw [normal];rfl

#print axioms complete_trace_producer_release
end PTX.Model.Tests.TensorMapHistory
