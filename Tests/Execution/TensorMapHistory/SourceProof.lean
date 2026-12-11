import Tests.Execution.TensorMapHistory.Model
namespace PTX.Model.Tests.TensorMapHistory

theorem producer_source_connected :
    (Source.decodeSingleEntryModule ProducerSource.module producerSymbols).map
      (fun entry=>entry.program)=.ok producerProgram := rfl

theorem consumer_source_connected :
    (Source.decodeSingleEntryModule ConsumerSource.module consumerSymbols).map
      (fun entry=>entry.program)=.ok consumerProgram := rfl

theorem producer_instructions_admitted : checkFoundationProgram producerProgram=.ok () := by decide
theorem consumer_instructions_admitted : checkFoundationProgram consumerProgram=.ok () := by decide

theorem maps_valid : oldMap.valid ∧ newMap.valid := by decide

#print axioms producer_source_connected
#print axioms consumer_source_connected
#print axioms producer_instructions_admitted
#print axioms consumer_instructions_admitted
end PTX.Model.Tests.TensorMapHistory
