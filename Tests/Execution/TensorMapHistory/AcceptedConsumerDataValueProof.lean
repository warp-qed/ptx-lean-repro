import Tests.Execution.TensorMapHistory.AcceptedElementPayloadProof
namespace PTX.Model.Tests.TensorMapHistory
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

private theorem actual_input_bytes_answer (oracle : Oracle) (query : Nat) (raw : BitVec 64)
    (payload : EncodedScalar)
    (read : readMemoryBytes (memory 1) (thread 1) oracle query .global raw 8 (by decide)=.ok (payload,query+1)) :
    oracle query=.bytes payload.size payload.bytes := by
  rw [ordinary_bytes_input] at read
  cases selected : readOracleBytes oracle query 8 (by decide) with
  | error fault=>rw [selected] at read;cases read
  | ok actual=>
    rw [selected] at read
    change Except.ok (actual,query+1)=Except.ok (payload,query+1) at read
    have same:=(Prod.mk.inj (Except.ok.inj read)).1
    subst actual
    exact (readOracleBytes_sound oracle query 8 (by decide) payload selected).2

/-- Actual unknown TMA payloads are forced to the original first/second
input words by actual read events and original memory laws. The Oracle
answers below are CONCLUSIONS,never launch or consistency assumptions. -/
theorem accepted_consumer_data_values (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    ∃ oracle rounds access0 access1,
      readTensorMap2D oracle 0=.ok newMap ∧
      oracle 1=.bytes 8 (integerBytes 8 first) ∧ oracle 2=.bytes 8 (integerBytes 8 second) ∧
      consumerArrived.tma2DElements (geometry 1) (coord 1) (memory 1) oracle tmaSpec newMap 0 0 0 1=
        .ok (3,consumerEffects first second) ∧
      (∀ n<rounds,readOracle oracle (3+n)=.ok (.predicate false)) ∧
      readOracle oracle (3+rounds)=.ok (.predicate true) ∧
      access0.footprint.space=.shared (thread 1).cta ∧ access1.footprint.space=.shared (thread 1).cta ∧
      (∀ index event,(consumerSourceEvents newMap (consumerEffects first second) rounds access0 access1)[index]?=some event →
        (witness.graph (.stream trace memoryPlan)).event? (trace.offset 1+(index+1))=some event ∧
        (witness.graph (.stream trace memoryPlan)).layoutAt (trace.offset 1+(index+1))=
          memoryPlan.layout trace 1 (memory 1).layout) ∧
      ∀ event operation access,event∈trace.events → event.memory?=some operation → operation.write=some access →
        access.footprint.space=.shared (thread 1).cta → event∈consumerEffects first second := by
  obtain ⟨oracle,effects,query,rounds,access0,access1,chosen,data,earlier,selected,shared0,shared1,embedded,writeInventory⟩:=
    accepted_consumer_new_map_source profile first second trace complete witness constraints
  obtain ⟨payload0,payload1,read0,write0,read1,write1,size0,size1,bytes0,bytes1,madeRead0,madeWrite0,madeRead1,madeWrite1,events,queryEq⟩:=
    consumer_new_map_data_source oracle query effects data
  have firstEvent:=embedded 9
    ⟨.asynchronous (thread 1) 6 0 1,.memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some read0,none⟩⟩
    (by rw [events];rfl)
  have secondEvent:=embedded 11
    ⟨.asynchronous (thread 1) 6 0 3,.memory ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some read1,none⟩⟩
    (by rw [events];rfl)
  have firstMemory : (witness.graph (.stream trace memoryPlan)).memory? (trace.offset 1+10)=
      some ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some read0,none⟩ := by
    simp only [ExecutionGraph.memory?,firstEvent.1,Option.bind_some,Event.memory?]
  have secondMemory : (witness.graph (.stream trace memoryPlan)).memory? (trace.offset 1+12)=
      some ⟨.gpuThread (thread 1),.load,⟨.weak,none,.async⟩,some read1,none⟩ := by
    simp only [ExecutionGraph.memory?,secondEvent.1,Option.bind_some,Event.memory?]
  have firstPayload:=accepted_tensor_element_payload profile first second trace complete witness constraints (trace.offset 1+10)
    ⟨0,by decide⟩ payload0 size0 read0 madeRead0 firstMemory firstEvent.2
  have secondPayload:=accepted_tensor_element_payload profile first second trace complete witness constraints (trace.offset 1+12)
    ⟨1,by decide⟩ payload1 size1 read1 madeRead1 secondMemory secondEvent.2
  change payload0=⟨8,by decide,integerBytes 8 first⟩ at firstPayload
  change payload1=⟨8,by decide,integerBytes 8 second⟩ at secondPayload
  subst payload0
  subst payload1
  have read0Eq:=Except.ok.inj (madeRead0.symm.trans (source_access ⟨0,by decide⟩ first))
  have write0Eq:=Except.ok.inj (madeWrite0.symm.trans (shared_access ⟨0,by decide⟩ first))
  have read1Eq:=Except.ok.inj (madeRead1.symm.trans (source_access ⟨1,by decide⟩ second))
  have write1Eq:=Except.ok.inj (madeWrite1.symm.trans (shared_access ⟨1,by decide⟩ second))
  subst read0
  subst write0
  subst read1
  subst write1
  have effectsEq : effects=consumerEffects first second:=events
  subst query
  have answer0:=actual_input_bytes_answer oracle 1 1024 ⟨8,by decide,integerBytes 8 first⟩ bytes0
  have answer1:=actual_input_bytes_answer oracle 2 1032 ⟨8,by decide,integerBytes 8 second⟩ bytes1
  refine ⟨oracle,rounds,access0,access1,chosen,answer0,answer1,?_,earlier,selected,shared0,shared1,?_,?_⟩
  · simpa only [effectsEq] using data
  · intro index event atSource
    apply embedded index event
    simpa only [effectsEq] using atSource
  · simpa only [effectsEq] using writeInventory

#print axioms accepted_consumer_data_values
end PTX.Model.Tests.TensorMapHistory
