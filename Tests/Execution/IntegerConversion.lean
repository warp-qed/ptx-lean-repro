import Common.Proof.Values.Integer16FrameRules
import Common.Proof

namespace PTX.Tests.IntegerConversionExecution
open PTX.Model

theorem unsigned_conversion_preserves_value (value : BitVec 32) :
    (IntegerConversion.apply ⟨false,.w32,false,.w64⟩ value).toNat = value.toNat :=
  unsigned_32_to_64_value value

theorem ordinary_conversion_execution (s : MachineState) (g : LaunchGeometry)
    (t : ThreadCoord g) (profile : MachineProfile) (O : Oracle)
    (dst : Register) (value : BitVec 32) :
    s.evalScalar g t profile O
      (.integerConvert ⟨false,.w32,false,.w64⟩ dst (.immediate (.bits 32 value))) =
      .ok (s.advance.write dst (.bits 64 (value.setWidth 64))) := by
  simp [MachineState.evalScalar,MachineState.readMoveOperand,MachineState.operand,
    MachineState.bits,IntegerWidth.bits,IntegerConversion.apply,pure,Except.pure,bind,Except.bind]
  rfl

theorem volatile_conversion_records_actual_sample (s : MachineState) (g : LaunchGeometry)
    (t : ThreadCoord g) (profile : MachineProfile) (O : Oracle)
    (dst : Register) (value : BitVec 32)
    (sample : O s.query = .scalar (.bits 32 value)) :
    s.evalScalar g t profile O
      (.integerConvert ⟨false,.w32,false,.w64⟩ dst (.special .warpId)) =
      .ok (({s with
        query := s.query+1
        events := s.events ++ [(⟨.program ⟨g.threadId t,s.instruction,0,0⟩,
          .placementRead ⟨.warpId,value⟩⟩ : Event SymbolicByte)]}).advance.write dst
            (.bits 64 (value.setWidth 64))) := by
  simp [MachineState.evalScalar,MachineState.readMoveOperand,MachineState.readOracle,
    sample,MachineState.bits,IntegerWidth.bits,IntegerConversion.apply,pure,Except.pure,bind,Except.bind,Except.mapError]
  rfl

theorem unsupported_width_rejected :
    (foundationScalarReason 1
      (.integerConvert ⟨false,.w8,false,.w64⟩ 0 (.immediate (.bits 8 0)))).isSome = true := rfl

theorem scalar_matmul_conversion_admitted :
    foundationScalarReason 1
      (.integerConvert ⟨false,.w32,false,.w64⟩ 0 (.register 1)) = none := rfl

#print axioms unsigned_conversion_preserves_value
#print axioms ordinary_conversion_execution
#print axioms volatile_conversion_records_actual_sample
#print axioms unsupported_width_rejected
#print axioms scalar_matmul_conversion_admitted
end PTX.Tests.IntegerConversionExecution
