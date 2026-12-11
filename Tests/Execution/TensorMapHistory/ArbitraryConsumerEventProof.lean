import Tests.Execution.TensorMapHistory.ArbitraryProducerEventProof
import Tests.Execution.TensorMapHistory.PublicationEventProof
import Common.Proof.Composition.SequentialMemoryOrderingRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Direct facts about the actual consumer prefix. No descriptor value,
first-success wait,Observer payload or memory-law applicability is fixed. -/
structure ConsumerPrefixEvidence (graph : ExecutionGraph SymbolicByte)
    (start : Nat) (map : TensorMap2D) (layout : Layout) : Prop where
  boundaryStart : graph.event? start=some ⟨.boundary (geometry 1).launch,.boundary .kernelStart⟩
  threadStart : graph.event? (start+1)=some ⟨.program ⟨thread 1,0,0,0⟩,.threadStart⟩
  acquire : graph.event? (start+3)=some acquireEvent
  descriptorIssue : graph.event? (start+8)=some descriptorIssueEvent
  descriptorRead : graph.event? (start+9)=some (consumerDescriptorEvent map)
  acquireLayout : graph.layoutAt (start+3)=layout
  readLayout : graph.layoutAt (start+9)=layout

/-- The real API finish/start edge and ranged acquire/descriptor read in
ANY complete history,using the actual preceding Observer-domain offset. -/
theorem complete_trace_consumer_prefix (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness) :
    ∃ map,ConsumerPrefixEvidence (witness.graph (.stream trace memoryPlan)) (trace.offset 1) map
      (memoryPlan.layout trace 1 (memory 1).layout) ∧ trace.apiSW 8 (trace.offset 1) := by
  cases trace with
  | cons producer tail=>
    cases tail with
    | cons consumer remaining=>
      cases remaining
      let trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final:=
        SequentialTrace.cons producer (SequentialTrace.cons consumer (SequentialTrace.nil final))
      obtain ⟨map,effects,query,rounds,access0,access1,_,_,_,_,_,_,events,_⟩:=
        completed_consumer_candidate_source profile _ consumer.execution complete.2.1
      have normal : consumer.execution.events=consumerSourceEvents map effects rounds access0 access1:=events
      have lift (id : Nat) (event : Event SymbolicByte) (actual : consumer.events[id]?=some event) :
          (witness.graph (.stream trace memoryPlan)).event? (trace.offset 1+id)=some event := by
        obtain ⟨bound,value⟩:=List.getElem?_eq_some_iff.mp actual
        exact (memoryPlan.graph_event_at_stage trace witness.rf witness.co witness.sc 1
          ⟨_,consumer⟩ rfl ⟨id,bound⟩).trans (congrArg some value)
      have layout (id : Nat) (event : Event SymbolicByte) (actual : consumer.events[id]?=some event) :
          (witness.graph (.stream trace memoryPlan)).layoutAt (trace.offset 1+id)=
            memoryPlan.layout trace 1 (memory 1).layout := by
        have bound:=(List.getElem?_eq_some_iff.mp actual).1
        exact memoryPlan.graph_layoutAt trace witness.rf witness.co witness.sc (trace.offset 1+id) _
          (trace.locate_at_stage 1 ⟨_,consumer⟩ rfl ⟨id,bound⟩)
      have atStart : consumer.events[0]?=some ⟨.boundary (geometry 1).launch,.boundary .kernelStart⟩:=rfl
      have atThread : consumer.events[1]?=some ⟨.program ⟨thread 1,0,0,0⟩,.threadStart⟩ := by
        change ([_]++consumer.execution.events++[_]++consumer.observerEvents)[1]?=_
        rw [normal];rfl
      have atAcquire : consumer.events[3]?=some acquireEvent := by
        change ([_]++consumer.execution.events++[_]++consumer.observerEvents)[3]?=_
        rw [normal];rfl
      have atIssue : consumer.events[8]?=some descriptorIssueEvent := by
        change ([_]++consumer.execution.events++[_]++consumer.observerEvents)[8]?=_
        rw [normal];rfl
      have atRead : consumer.events[9]?=some (consumerDescriptorEvent map) := by
        change ([_]++consumer.execution.events++[_]++consumer.observerEvents)[9]?=_
        rw [normal];rfl
      refine ⟨map,⟨?_,lift 1 _ atThread,lift 3 _ atAcquire,lift 8 _ atIssue,lift 9 _ atRead,
        layout 3 _ atAcquire,layout 9 _ atRead⟩,?_⟩
      · simpa only [Nat.add_zero] using lift 0 _ atStart
      · obtain ⟨old,_,_,same⟩:=completed_producer_candidate_source profile _ producer.execution complete.1
        have count : producer.execution.events.length=7:=
          (congrArg List.length same).trans (producer_candidate_event_count profile _ old)
        have api:=trace.api_at_adjacent_snapshots 0 ⟨_,producer⟩ ⟨_,consumer⟩ rfl rfl complete.1 rfl
        change trace.apiSW (0+(1+producer.execution.events.length)) (trace.offset 1) at api
        simpa only [count] using api

#print axioms complete_trace_consumer_prefix
end PTX.Model.Tests.TensorMapHistory
