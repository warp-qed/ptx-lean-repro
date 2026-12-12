import Tests.Execution.TensorMapHistory.AcceptedObserverValueProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- The ACTUAL consumer Observer domain covers this allocated global byte.
Its chosen virtual representative,actual event id and stage-local layout are
retained;no canonical domain order or output map is assumed. -/
theorem actual_consumer_observation_read (profile : MachineProfile) (first second : BitVec 64)
    (producer : ObservedExecution ((producerStage profile).launch (inputImage first second)))
    {consumerInitial final : InitialMemory}
    (consumer : ObservedExecution ((consumerStage profile).launch consumerInitial))
    (witness : ConsistencyWitness) (address : BitVec 64) (byte : PhysicalByte)
    (resolved : (memory 1).layout ⟨.global 0,address⟩=some byte) (persistent : byte.allocation<3) :
    ∃ site read,(∃ device,site.address.space=.global device) ∧
      (witness.graph (.stream (twoStageTrace profile first second (final:=final) producer consumer) memoryPlan)).event? read=
        some (observerEvent (geometry 1).launch site (consumer.observed byte)) ∧
      (witness.graph (.stream (twoStageTrace profile first second (final:=final) producer consumer) memoryPlan)).toByteGraph.reads read byte (consumer.observed byte) := by
  let trace:=twoStageTrace profile first second (final:=final) producer consumer
  have covered:=consumer.domain.covers 0 address byte resolved
  obtain ⟨site,member,physical⟩:=List.mem_map.mp covered
  have eventMember : observerEvent (geometry 1).launch site (consumer.observed byte)∈consumer.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inr (List.mem_map.mpr ⟨site,member,by rw [physical];rfl⟩)
  obtain ⟨index,atIndex⟩:=List.mem_iff_getElem?.mp eventMember
  obtain ⟨bound,value⟩:=List.getElem?_eq_some_iff.mp atIndex
  let read:=trace.offset 1+index
  have actual : (witness.graph (.stream trace memoryPlan)).event? read=some
      (observerEvent (geometry 1).launch site (consumer.observed byte)):=
    (memoryPlan.graph_event_at_stage trace witness.rf witness.co witness.sc 1
      ⟨_,consumer⟩ rfl ⟨index,bound⟩).trans (congrArg some value)
  have layout : (witness.graph (.stream trace memoryPlan)).layoutAt read=memoryPlan.layout trace 1 (memory 1).layout:=
    memoryPlan.graph_layoutAt trace witness.rf witness.co witness.sc _ _
      (trace.locate_at_stage 1 ⟨_,consumer⟩ rfl ⟨index,bound⟩)
  have localMap : (memory 1).layout site.address=some byte:=by
    simpa only [SequentialStage.launch,consumerStage,physical] using consumer.domain.resolved site member
  have mapped : (witness.graph (.stream trace memoryPlan)).layoutAt read site.address=some byte := by
    rw [layout]
    unfold SequentialMemoryPlan.layout
    rw [localMap]
    exact arbitrary_persistent_resolution trace 1 byte persistent
  let access : MemoryAccess SymbolicByte:=⟨singletonFootprint site.address,fun _=>consumer.observed byte⟩
  let operation : MemoryOperation SymbolicByte:=⟨.observer (geometry 1).launch,.load,
    ⟨.relaxed,some .sys,.generic⟩,some access,none⟩
  have found : (witness.graph (.stream trace memoryPlan)).memory? read=some operation := by
    simp only [operation,access,ExecutionGraph.memory?,actual,Option.bind_some,observerEvent,Event.memory?]
  have atSite : access.atAddress site.address=some (consumer.observed byte) := by
    have selected:=access.atAddress_byteAt ⟨0,by change 0<1;decide⟩
    have same : access.footprint.byteAt ⟨0,by change 0<1;decide⟩=site.address:=singletonFootprint_byte site.address
    rw [same] at selected
    exact selected
  exact ⟨site,read,consumer.domain.global site member,actual,operation,found,access,rfl,site.address,atSite,mapped⟩

/-- Full final global output on ALL160 allocated bytes:updated descriptor,
unchanged old tensor,and the original first/second new tensor bytes. -/
def HistoryGlobalPost (first second : BitVec 64) (output : InitialMemory) : Prop :=
  (∀ index : Fin 128,output ⟨0,index.val⟩=.tensorMapFragment newMap index) ∧
  (∀ index : Fin 16,output ⟨1,index.val⟩=
    integerBytes 8 (if index.val<8 then (3 : BitVec 64) else 7) ⟨index.val%8,by omega⟩) ∧
  (∀ index : Fin 16,output ⟨2,index.val⟩=
    integerBytes 8 (if index.val<8 then first else second) ⟨index.val%8,by omega⟩)

/-- Actual consumer observation values,from its actual domain's reads and
the SAME original22-field witness. No proposedOutput assumption appears. -/
theorem accepted_consumer_observed_post (profile : MachineProfile) (first second : BitVec 64)
    (producer : ObservedExecution ((producerStage profile).launch (inputImage first second)))
    {consumerInitial final : InitialMemory}
    (consumer : ObservedExecution ((consumerStage profile).launch consumerInitial))
    (witness : ConsistencyWitness)
    (complete : (twoStageTrace profile first second (final:=final) producer consumer).Complete)
    (constraints : CandidateConstraints (.stream (twoStageTrace profile first second (final:=final) producer consumer) memoryPlan) witness) :
    HistoryGlobalPost first second consumer.observed := by
  let trace:=twoStageTrace profile first second (final:=final) producer consumer
  refine ⟨?_,?_,?_⟩
  · intro index
    obtain ⟨site,read,global,actual,reading⟩:=actual_consumer_observation_read profile first second producer consumer witness
      (descriptorSite index).address.offset ⟨0,index.val⟩ (descriptor_site_resolved 1 index) (by change 0<3;decide)
    exact accepted_observer_descriptor_byte profile first second trace complete witness constraints read ⟨1,by decide⟩ site _ global actual index reading
  · intro index
    obtain ⟨site,read,_,_,reading⟩:=actual_consumer_observation_read profile first second producer consumer witness
      (oldTensorSite index).address.offset ⟨1,index.val⟩ (old_site_resolved 1 index) (by change 1<3;decide)
    have value:=accepted_tensor_input_read_value profile trace complete witness constraints ⟨1,index.val⟩ (Or.inl rfl) read _ reading
    simpa [inputImage,index.isLt] using value
  · intro index
    obtain ⟨site,read,_,_,reading⟩:=actual_consumer_observation_read profile first second producer consumer witness
      (newTensorSite index).address.offset ⟨2,index.val⟩ (new_site_resolved 1 index) (by change 2<3;decide)
    exact accepted_new_tensor_input_byte profile first second trace complete witness constraints index read _ reading

#print axioms actual_consumer_observation_read
#print axioms accepted_consumer_observed_post
end PTX.Model.Tests.TensorMapHistory
