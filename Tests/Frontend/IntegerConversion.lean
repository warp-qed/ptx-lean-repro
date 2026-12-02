import Frontend.Memory

namespace PTX.Tests.IntegerConversionFrontend
open PTX.Model PTX.Model.Source

def env : OperandEnvironment :=
  ⟨[⟨"%r".toList,2,32⟩,⟨"%rd".toList,2,64⟩],[]⟩

theorem scalar_matmul_widening_decoded :
    decodeEntryOpcode env [] "cvt.u64.u32" [.register "%rd0",.register "%r0"] =
      .ok (.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 2 (.register 0))) := rfl

theorem signed_source_preserved :
    decodeIntegerConversionOpcode env "cvt.u64.s32" [.register "%rd0",.register "%r0"] =
      .ok (.scalar (.integerConvert ⟨true,.w32,false,.w64⟩ 2 (.register 0))) := rfl

theorem volatile_special_register_retained :
    decodeIntegerConversionOpcode env "cvt.u64.u32" [.register "%rd0",.register "%warpid"] =
      .ok (.scalar (.integerConvert ⟨false,.w32,false,.w64⟩ 2 (.special .warpId))) := rfl

theorem unconnected_conversion_forms_rejected :
    (decodeEntryOpcode env [] "cvt.sat.u64.s32"
      [.register "%rd0",.register "%r0"]).toOption.isNone = true ∧
    (decodeEntryOpcode env [] "cvt.rn.u64.u32"
      [.register "%rd0",.register "%r0"]).toOption.isNone = true ∧
    (decodeEntryOpcode env [] "cvt.u64.f32"
      [.register "%rd0",.register "%r0"]).toOption.isNone = true ∧
    (decodeEntryOpcode env [] "cvt.u64.u8"
      [.register "%rd0",.register "%r0"]).toOption.isNone = true ∧
    (decodeEntryOpcode env [] "cvt.u32.u32"
      [.register "%rd0",.register "%r0"]).toOption.isNone = true := by decide

#print axioms scalar_matmul_widening_decoded
#print axioms signed_source_preserved
#print axioms volatile_special_register_retained
#print axioms unconnected_conversion_forms_rejected
end PTX.Tests.IntegerConversionFrontend
