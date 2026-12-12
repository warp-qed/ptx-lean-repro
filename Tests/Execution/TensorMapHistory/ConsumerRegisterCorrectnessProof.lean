import Tests.Execution.TensorMapHistory.ConsumerTailWordSourceProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Every byte of the ACTUAL typed shared load at this literal slot. -/
theorem actual_literal_shared_load_reads (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (witness : ConsistencyWitness) (read : Nat) (slot : Fin 2) (word : BitVec 64)
    (actual : (witness.graph (.stream trace memoryPlan)).memory? read=some
      ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some (sharedAccess slot word),none⟩)
    (layout : (witness.graph (.stream trace memoryPlan)).layoutAt read=memoryPlan.layout trace 1 (memory 1).layout)
    (byte : Fin 8) :
    (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read ⟨6,8*slot.val+byte.val⟩ (integerBytes 8 word byte) := by
  have localMap : (memory 1).layout ((sharedAccess slot word).footprint.byteAt byte)=some ⟨6,8*slot.val+byte.val⟩:=by
    fin_cases slot <;> fin_cases byte <;> rfl
  have mapped : (witness.graph (.stream trace memoryPlan)).layoutAt read ((sharedAccess slot word).footprint.byteAt byte)=some ⟨6,8*slot.val+byte.val⟩ := by
    rw [layout]
    unfold SequentialMemoryPlan.layout
    rw [localMap]
    exact arbitrary_consumer_shared_resolution profile trace _
  exact ⟨_,actual,sharedAccess slot word,rfl,(sharedAccess slot word).footprint.byteAt byte,
    (sharedAccess slot word).atAddress_byteAt byte,mapped⟩

/-- Integer codec injectivity decodes the actual complete64-bit word from
the eight real read bytes already forced by original memory laws. -/
theorem accepted_literal_shared_load_word (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (read : Nat) (slot : Fin 2) (word : BitVec 64)
    (actual : (witness.graph (.stream trace memoryPlan)).memory? read=some
      ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some (sharedAccess slot word),none⟩)
    (layout : (witness.graph (.stream trace memoryPlan)).layoutAt read=memoryPlan.layout trace 1 (memory 1).layout) :
    word=if slot.val=0 then first else second := by
  apply integerBytes_injective 8
  intro byte
  have reading:=actual_literal_shared_load_reads profile trace witness read slot word actual layout byte
  exact accepted_shared_load_byte_value profile first second trace complete witness constraints read
    (sharedAccess slot word) actual rfl slot byte _ reading

/-- Assemble the two ACTUAL snapshots,retaining the public stage input
initialization and arbitrary raw handoff/final image. -/
noncomputable def twoStageTrace (profile : MachineProfile) (first second : BitVec 64)
    {consumerInitial final : InitialMemory}
    (producer : ObservedExecution ((producerStage profile).launch (inputImage first second)))
    (consumer : ObservedExecution ((consumerStage profile).launch consumerInitial)) :
    SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final :=
  .cons producer (.cons consumer (.nil final))

/-- The complete ACTUAL consumer register result,including arbitrary
finite failed polls and arbitrary proposed Oracle/Observer outputs. -/
theorem accepted_consumer_register_values (profile : MachineProfile) (first second : BitVec 64)
    (producer : ObservedExecution ((producerStage profile).launch (inputImage first second)))
    {consumerInitial final : InitialMemory}
    (consumer : ObservedExecution ((consumerStage profile).launch consumerInitial))
    (witness : ConsistencyWitness)
    (complete : (twoStageTrace profile first second (final:=final) producer consumer).Complete)
    (constraints : CandidateConstraints (.stream (twoStageTrace profile first second (final:=final) producer consumer) memoryPlan) witness) :
    (consumer.execution.finalState (coord 1)).registers 1=some (.bits 64 first) ∧
      (consumer.execution.finalState (coord 1)).registers 2=some (.bits 64 second) := by
  let trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final:=
    SequentialTrace.cons producer (SequentialTrace.cons consumer (SequentialTrace.nil final))
  obtain ⟨map,effects,query,rounds,word0,word1,_,_,_,_,_,_,events,_,reg0,reg1⟩:=
    completed_consumer_candidate_word_source profile _ consumer.execution complete.2.1
  have normal : consumer.execution.events=consumerSourceEvents map effects rounds
      (sharedAccess ⟨0,by decide⟩ word0) (sharedAccess ⟨1,by decide⟩ word1):=events
  have lift (event : Event SymbolicByte) (member : event∈consumer.execution.events) :
      ∃ id,(witness.graph (.stream trace memoryPlan)).event? id=some event ∧
        (witness.graph (.stream trace memoryPlan)).layoutAt id=memoryPlan.layout trace 1 (memory 1).layout := by
    obtain ⟨index,actual⟩:=List.mem_iff_getElem?.mp member
    have inside : consumer.events[index+1]?=some event := by
      have bound:=(List.getElem?_eq_some_iff.mp actual).1
      simp only [ObservedExecution.events,List.cons_append,List.nil_append,List.append_assoc,List.getElem?_cons_succ]
      simpa only [List.getElem?_append,ite_eq_left bound] using actual
    obtain ⟨bound,value⟩:=List.getElem?_eq_some_iff.mp inside
    exact ⟨trace.offset 1+(index+1),(memoryPlan.graph_event_at_stage trace witness.rf witness.co witness.sc 1
      ⟨_,consumer⟩ rfl ⟨index+1,bound⟩).trans (congrArg some value),
      memoryPlan.graph_layoutAt trace witness.rf witness.co witness.sc _ _
        (trace.locate_at_stage 1 ⟨_,consumer⟩ rfl ⟨index+1,bound⟩)⟩
  have firstMember : consumerSourceReadEvent (9+2*rounds) (sharedAccess ⟨0,by decide⟩ word0)∈consumer.execution.events := by
    rw [normal]
    simp [consumerSourceEvents]
  have secondMember : consumerSourceReadEvent (10+2*rounds) (sharedAccess ⟨1,by decide⟩ word1)∈consumer.execution.events := by
    rw [normal]
    simp [consumerSourceEvents]
  obtain ⟨read0,firstAt,firstLayout⟩:=lift _ firstMember
  obtain ⟨read1,secondAt,secondLayout⟩:=lift _ secondMember
  have firstMemory : (witness.graph (.stream trace memoryPlan)).memory? read0=some
      ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some (sharedAccess ⟨0,by decide⟩ word0),none⟩ := by
    simp only [ExecutionGraph.memory?,firstAt,Option.bind_some,consumerSourceReadEvent,Event.memory?]
  have secondMemory : (witness.graph (.stream trace memoryPlan)).memory? read1=some
      ⟨.gpuThread (thread 1),.load,⟨.weak,none,.generic⟩,some (sharedAccess ⟨1,by decide⟩ word1),none⟩ := by
    simp only [ExecutionGraph.memory?,secondAt,Option.bind_some,consumerSourceReadEvent,Event.memory?]
  have firstValue:=accepted_literal_shared_load_word profile first second trace complete witness constraints read0 ⟨0,by decide⟩ word0 firstMemory firstLayout
  have secondValue:=accepted_literal_shared_load_word profile first second trace complete witness constraints read1 ⟨1,by decide⟩ word1 secondMemory secondLayout
  change word0=first at firstValue
  change word1=second at secondValue
  rw [firstValue] at reg0
  rw [secondValue] at reg1
  exact ⟨reg0,reg1⟩

/-- Post over the ACTUAL consumer snapshot and every actual launched thread.
The literal launch has one thread;the definition does not select an Oracle. -/
def ConsumerRegistersPost (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final) : Prop :=
  ∀ snapshot,trace.snapshots[1]?=some snapshot → ∀ thread∈snapshot.kernel.geometry.threadCoords,
    (snapshot.observed.execution.finalState thread).registers 1=some (.bits 64 first) ∧
    (snapshot.observed.execution.finalState thread).registers 2=some (.bits 64 second)

/-- Original Consistent+Complete universally imply the actual two loaded
register words. No guard/expected Oracle/value premise is added to the Pre. -/
theorem accepted_complete_consumer_registers (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness) :
    ConsumerRegistersPost profile first second trace := by
  cases trace with
  | cons producer tail=>
    cases tail with
    | cons consumer remaining=>
      cases remaining
      intro snapshot found thread member
      change ([⟨_,producer⟩,⟨_,consumer⟩] : List SequentialSnapshot)[1]?=some snapshot at found
      simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.some.injEq] at found
      subst snapshot
      change thread∈(geometry 1).threadCoords at member
      rw [show (geometry 1).threadCoords=[coord 1] from rfl] at member
      have same:=List.mem_singleton.mp member
      subst thread
      exact accepted_consumer_register_values profile first second producer consumer witness complete constraints

theorem consistent_complete_consumer_registers (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (consistent : Consistent (.stream trace memoryPlan)) :
    ConsumerRegistersPost profile first second trace := by
  obtain ⟨witness,constraints⟩:=consistent.2
  exact accepted_complete_consumer_registers profile first second trace complete witness constraints

#print axioms actual_literal_shared_load_reads
#print axioms accepted_literal_shared_load_word
#print axioms accepted_consumer_register_values
#print axioms accepted_complete_consumer_registers
#print axioms consistent_complete_consumer_registers
end PTX.Model.Tests.TensorMapHistory
