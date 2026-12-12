import Tests.Execution.TensorMapHistory.AcceptedConsumerMapSourceProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Actual source/physical classification excludes every writer from both
persistent tensor allocations,without assuming a read value or race guard. -/
theorem accepted_tensor_input_unwritten (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (byte : PhysicalByte) (tensor : byte.allocation=1 ∨ byte.allocation=2)
    (id : Nat) (value : SymbolicByte) :
    ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.writes id byte value := by
  intro writing
  have allocation:=actual_write_allocation profile trace complete witness constraints id byte value writing
  rcases tensor with one | two <;> rcases allocation with descriptor | shared <;> omega

theorem accepted_tensor_input_untainted (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (byte : PhysicalByte) (tensor : byte.allocation=1 ∨ byte.allocation=2) (read : Nat) :
    ¬(witness.graph (.stream trace memoryPlan)).toByteGraph.tainted
      (witness.graph (.stream trace memoryPlan)).po (witness.cause (.stream trace memoryPlan)) read byte := by
  rintro (⟨write,value,writing,_⟩ | ⟨write,_,value,_,writing,_⟩)
  all_goals exact accepted_tensor_input_unwritten profile trace complete witness constraints byte tensor write value writing

/-- Original read-source and value-agreement laws now determine every real
read of either tensor from the stream's SAME incoming W0. The global guard
and absence of taint/writers are all derived,not additional premises. -/
theorem accepted_tensor_input_read_value (profile : MachineProfile)
    {incoming final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] incoming final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (byte : PhysicalByte) (tensor : byte.allocation=1 ∨ byte.allocation=2)
    (read : Nat) (observed : SymbolicByte)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read byte observed) :
    observed=incoming byte := by
  have applicable:=accepted_actual_no_mixed_size_race profile trace complete witness constraints
  have laws:=constraints.enabled_memory_laws applicable
  have untainted:=accepted_tensor_input_untainted profile trace complete witness constraints byte tensor read
  obtain ⟨source,existsSource,selected,_⟩:=laws.sources read byte ⟨observed,reading⟩ untainted
  cases source with
  | initial=>
    have value:=laws.values read byte .initial observed reading untainted selected
    change memoryPlan.initialImage trace byte=observed at value
    rw [arbitrary_persistent_W0 trace byte (by rcases tensor with one | two <;> omega)] at value
    exact value.symm
  | event id=>
    obtain ⟨value,writing⟩:=existsSource
    exact False.elim (accepted_tensor_input_unwritten profile trace complete witness constraints byte tensor id value writing)

/-- Every actual byte read from the updated descriptor's tensor allocation
has the corresponding original input word's byte. -/
theorem accepted_new_tensor_input_byte (profile : MachineProfile) (first second : BitVec 64)
    {final : InitialMemory}
    (trace : SequentialTrace [producerStage profile,consumerStage profile] (inputImage first second) final)
    (complete : trace.Complete) (witness : ConsistencyWitness)
    (constraints : CandidateConstraints (.stream trace memoryPlan) witness)
    (offset : Fin 16) (read : Nat) (observed : SymbolicByte)
    (reading : (witness.graph (.stream trace memoryPlan)).toByteGraph.reads read ⟨2,offset.val⟩ observed) :
    observed=integerBytes 8 (if offset.val<8 then first else second) ⟨offset.val%8,by omega⟩ := by
  have value:=accepted_tensor_input_read_value profile trace complete witness constraints ⟨2,offset.val⟩ (Or.inr rfl) read observed reading
  simpa [inputImage,offset.isLt] using value

#print axioms accepted_tensor_input_unwritten
#print axioms accepted_tensor_input_untainted
#print axioms accepted_tensor_input_read_value
#print axioms accepted_new_tensor_input_byte
end PTX.Model.Tests.TensorMapHistory
