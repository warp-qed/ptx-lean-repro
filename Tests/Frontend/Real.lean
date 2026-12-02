import Frontend.Real

namespace PTX.Tests.BasicRealFrontend
open PTX.Model PTX.Model.Source
def env : OperandEnvironment :=
  ⟨[⟨"%f".toList,4,32⟩,⟨"%r".toList,3,32⟩,⟨"%rd".toList,2,64⟩],[]⟩

theorem binary_literals_preserve_exact_one :
    hexadecimalRealLiteral .f32 "0f3f800000"=.ok (1:ℚ) ∧
    hexadecimalRealLiteral .f32 "0fbf800000"=.ok (-1:ℚ) ∧
    hexadecimalRealLiteral .f64 "0d3ff0000000000000"=.ok (1:ℚ) := by
  constructor
  · change finiteBinaryLiteral 8 23 127 1065353216=.ok (1:ℚ)
    norm_num [finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]
  · constructor
    · change finiteBinaryLiteral 8 23 127 3212836864=.ok (-1:ℚ)
      norm_num [finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]
    · change finiteBinaryLiteral 11 52 1023 4607182418800017408=.ok (1:ℚ)
      norm_num [finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]

theorem nonreal_literals_rejected :
    (hexadecimalRealLiteral .f32 "0f7f800000").toOption.isNone=true ∧
    (hexadecimalRealLiteral .f32 "0f7fc00000").toOption.isNone=true := by decide

theorem fma_modifier_and_operands_preserved :
    decodeEntryRealOpcode env "fma.rn.f32"
      [.register "%f0",.register "%f1",.register "%f2",.register "%f3"]=
    .ok (.scalar (.realFma .f32 ⟨some .rn,.precise,false,false⟩ 0
      (.register 1) (.register 2) (.register 3))) := rfl

theorem fma_unconnected_modifier_rejected :
    (decodeEntryRealOpcode env "fma.rn.ftz.f32"
      [.register "%f0",.register "%f1",.register "%f2",.register "%f3"]).toOption.isNone=true := rfl

theorem zero_move_has_real_zero :
    (match decodeEntryRealOpcode env "mov.f32" [.register "%f0",.literal "0f00000000"] with
      | .ok (.scalar (.move (.float .f32) 0 (.immediate (.real .f32 value))))=>value=0
      | _=>False) := by
  have zero : hexadecimalRealLiteral .f32 "0f00000000"=.ok (0:ℚ) := by
    change finiteBinaryLiteral 8 23 127 0=.ok (0:ℚ)
    norm_num [finiteBinaryLiteral,pure,Except.pure,bind,Except.bind]
  have source : realSourceOperand env .f32 (.literal "0f00000000")=
      .ok (.immediate (.real .f32 0)) := by
    simp [realSourceOperand,zero,pure,Except.pure,bind,Except.bind]
  have dst : destinationRegister env 32 (.register "%f0")=.ok 0 := rfl
  have tokens : opcodeTokens "mov.f32"=["mov","f32"] := rfl
  have parsed : decodeEntryRealOpcode env "mov.f32" [.register "%f0",.literal "0f00000000"]=
      .ok (.scalar (.move (.float .f32) 0 (.immediate (.real .f32 0)))) := by
    simp [decodeEntryRealOpcode,tokens,sourceRealFormat,FloatFormat.bytes,dst,source,
      pure,Except.pure,bind,Except.bind]
  rw [parsed]
  rfl

theorem wide_mad_uses_wide_addend :
    decodeIntegerMadOpcode env "mad.wide.u32"
      [.register "%rd0",.register "%r0",.register "%r1",.register "%rd1"]=
      .ok (.scalar (.integerMad .wide false .w32 7 (.register 4) (.register 5) (.register 8))) := rfl

theorem narrow_addend_in_wide_mad_rejected :
    (decodeIntegerMadOpcode env "mad.wide.u32"
      [.register "%rd0",.register "%r0",.register "%r1",.register "%r2"]).toOption.isNone=true := rfl

theorem real_f32_is_not_an_integer_word (value : ℝ) :
    ¬(ScalarType.raw .w32).accepts (.real .f32 value) := by
  simp [ScalarType.accepts,FloatFormat.isHalf]

#print axioms binary_literals_preserve_exact_one
#print axioms nonreal_literals_rejected
#print axioms fma_modifier_and_operands_preserved
#print axioms fma_unconnected_modifier_rejected
#print axioms zero_move_has_real_zero
#print axioms wide_mad_uses_wide_addend
#print axioms narrow_addend_in_wide_mad_rejected
#print axioms real_f32_is_not_an_integer_word
end PTX.Tests.BasicRealFrontend
