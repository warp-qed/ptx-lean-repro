import Common.PTX.Composition.SequentialStage
import Common.Proof.Composition.TensorMapSourceProtocolRules
namespace PTX.Model.SequentialStage

/-- All actual represented TMA invocations use the checked common input and
access constructors. Arbitrary state,geometry,Oracle and descriptor values
are quantified. This establishes source capability, not freshness,matching,
Consistent,Complete or program correctness. -/
theorem tensor_map_source_protocol (stage : SequentialStage) : stage.tensorMapSourceProtocol := by
  intro instruction member spec opcode s next thread oracle success
  exact MachineState.evalTma2D_source_provenance s next stage.geometry thread stage.memory oracle spec success

theorem represented_tensor_maps_supported (stage : SequentialStage) : stage.protocolSupported :=
  Or.inr stage.tensor_map_source_protocol

#print axioms tensor_map_source_protocol
end PTX.Model.SequentialStage
