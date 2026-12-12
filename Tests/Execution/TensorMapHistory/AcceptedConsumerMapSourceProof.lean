import Tests.Execution.TensorMapHistory.ArbitraryMemoryRegimeProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Symbolic whole-object bytes determine the represented descriptor.
This is an event-payload fact,not an assumption of native driver encoding. -/
theorem consumer_descriptor_event_injective (left right : TensorMap2D)
    (equal : consumerDescriptorEvent left=consumerDescriptorEvent right) : left=right := by
  have values:=congrArg (fun event : Event SymbolicByte=>event.memory?.bind
    (fun operation=>operation.read.bind (fun access=>access.atAddress ⟨.global 0,256⟩))) equal
  change some (SymbolicByte.tensorMapFragment left ⟨0,by decide⟩)=some (SymbolicByte.tensorMapFragment right ⟨0,by decide⟩) at values
  exact (SymbolicByte.tensorMapFragment.inj (Option.some.inj values)).1

/-- In an arbitrary accepted complete actual history,the actual consumer
Oracle answer is newMap. Its actual data evaluator,polling and entire source
list remain connected to the SAME graph with actual event-local layouts. -/
theorem accepted_consumer_new_map_source (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    ∃ oracle effects query rounds access0 access1,
      MachineState.readTensorMap2D oracle 0=.ok newMap ∧
      consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1) oracle tmaSpec newMap 0 0 0 1=.ok (query,effects) ∧
      (∀ n<rounds,MachineState.readOracle oracle (query+n)=.ok (.predicate false)) ∧
      MachineState.readOracle oracle (query+rounds)=.ok (.predicate true) ∧
      access0.footprint.space=.shared (thread 1).cta ∧ access1.footprint.space=.shared (thread 1).cta ∧
      (∀ index event,(consumerSourceEvents newMap effects rounds access0 access1)[index]?=some event →
        (witness.graph (.stream trace memoryPlan)).event? (trace.offset 1+(index+1))=some event ∧
        (witness.graph (.stream trace memoryPlan)).layoutAt (trace.offset 1+(index+1))=
          memoryPlan.layout trace 1 (memory 1).layout) ∧
      ∀ event operation access,event∈trace.events → event.memory?=some operation →
        operation.write=some access → access.footprint.space=.shared (thread 1).cta → event∈effects := by
  have applicable:=accepted_actual_no_mixed_size_race profile trace complete witness constraints
  have fresh:=accepted_initialized_consumer_map profile first second trace complete witness constraints applicable
  cases trace with
  | cons producer tail=>
    cases tail with
    | cons consumer remaining=>
      cases remaining
      let trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final:=
        SequentialTrace.cons producer (SequentialTrace.cons consumer (SequentialTrace.nil final))
      obtain ⟨map,effects,query,rounds,access0,access1,chosen,_,data,_,earlier,selected,events,_,shared0,shared1⟩:=
        completed_consumer_candidate_source_shared_tail profile _ consumer.execution complete.2.1
      have normal : consumer.execution.events=consumerSourceEvents map effects rounds access0 access1:=events
      have lift (index : Nat) (event : Event SymbolicByte) (actual : consumer.execution.events[index]?=some event) :
          (witness.graph (.stream trace memoryPlan)).event? (trace.offset 1+(index+1))=some event ∧
          (witness.graph (.stream trace memoryPlan)).layoutAt (trace.offset 1+(index+1))=
            memoryPlan.layout trace 1 (memory 1).layout := by
        have inside : consumer.events[index+1]?=some event := by
          have bound:=(List.getElem?_eq_some_iff.mp actual).1
          simp only [ObservedExecution.events,List.singleton_append,List.cons_append,List.nil_append,
            List.append_assoc,List.getElem?_cons_succ]
          simpa only [List.getElem?_append,ite_eq_left bound] using actual
        obtain ⟨bound,value⟩:=List.getElem?_eq_some_iff.mp inside
        exact ⟨(memoryPlan.graph_event_at_stage trace witness.rf witness.co witness.sc 1
          ⟨_,consumer⟩ rfl ⟨index+1,bound⟩).trans (congrArg some value),
          memoryPlan.graph_layoutAt trace witness.rf witness.co witness.sc _ _
            (trace.locate_at_stage 1 ⟨_,consumer⟩ rfl ⟨index+1,bound⟩)⟩
      have descriptorAt : consumer.execution.events[8]?=some (consumerDescriptorEvent map) := by
        rw [normal]
        rfl
      have actualDescriptor:=(lift 8 _ descriptorAt).1
      have mapEqual:=consumer_descriptor_event_injective map newMap (Option.some.inj (actualDescriptor.symm.trans fresh))
      subst map
      refine ⟨consumer.execution.oracle (coord 1),effects,query,rounds,access0,access1,chosen,data,earlier,selected,shared0,shared1,?_,?_⟩
      · intro index event atSource
        apply lift index event
        exact Eq.mpr (congrArg (fun es=>es[index]?=some event) normal) atSource
      · intro event operation access member kind writing shared
        rw [SequentialTrace.events_cons,SequentialTrace.events_cons,SequentialTrace.events_nil,List.append_nil] at member
        rcases List.mem_append.mp member with fromProducer | later
        · have actual:=producer.write_event_in_execution event operation access fromProducer kind writing
          obtain ⟨old,_,_,footprint⟩:=completed_producer_write_source profile _ producer.execution complete.1
            event operation access actual kind writing
          rw [footprint] at shared
          cases shared
        · have actual:=consumer.write_event_in_execution event operation access later kind writing
          have sourceMember : event∈consumerSourceEvents newMap effects rounds access0 access1:=
            Eq.mp (congrArg (fun es=>event∈es) normal) actual
          exact consumer_source_write_is_effect newMap effects rounds access0 access1 event operation access sourceMember kind writing

#print axioms consumer_descriptor_event_injective
#print axioms accepted_consumer_new_map_source
end PTX.Model.Tests.TensorMapHistory
