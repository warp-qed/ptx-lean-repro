import Frontend.Scalar

namespace PTX.Model.Tests.ScalarSource
open Source

def env : OperandEnvironment :=
  ⟨[⟨"%r".toList,4,32⟩,⟨"%rd".toList,8,64⟩,⟨"%p".toList,2,1⟩],[]⟩

theorem tid_move_keeps_special_operand :
    decodeEntryScalarOpcode env [] "mov.u32" [.register "%r0",.register "%tid.x"] =
      .ok (.scalar (.move (.unsigned .w32) 0 (.special .tidX))) := rfl
theorem warp_move_keeps_volatile_operand :
    decodeEntryScalarOpcode env [] "mov.u32" [.register "%r0",.register "%warpid"] =
      .ok (.scalar (.move (.unsigned .w32) 0 (.special .warpId))) := rfl
theorem capacity_move_keeps_external_operand :
    decodeEntryScalarOpcode env [] "mov.u32" [.register "%r0",.register "%nwarpid"] =
      .ok (.scalar (.move (.unsigned .w32) 0 (.special .nwarpId))) := rfl
theorem grid_move_keeps_64_bits :
    decodeEntryScalarOpcode env [] "mov.u64" [.register "%rd0",.register "%gridid"] =
      .ok (.scalar (.move (.unsigned .w64) 4 (.special .gridId))) := rfl
theorem unsupported_legacy_special_width_rejected :
    (decodeEntryScalarOpcode env [] "mov.u16"
      [.register "%r0",.register "%tid.x"]).toOption = none := rfl
theorem unknown_special_register_rejected :
    (decodeEntryScalarOpcode env [] "mov.u32"
      [.register "%r0",.register "%smid"]).toOption = none := rfl
theorem integer_add_preserves_width_and_operands :
    decodeEntryScalarOpcode env [] "add.u32"
      [.register "%r3",.register "%r1",.register "%r2"] =
      .ok (.scalar (.integerBinary .add false .w32 3 (.register 1) (.register 2))) := rfl
theorem signed_sub_preserves_interpretation :
    decodeEntryScalarOpcode env [] "sub.s64"
      [.register "%rd2",.register "%rd0",.register "%rd1"] =
      .ok (.scalar (.integerBinary .sub true .w64 6 (.register 4) (.register 5))) := rfl
theorem wide_product_changes_destination_width :
    decodeEntryScalarOpcode env [] "mul.wide.u32"
      [.register "%rd4",.register "%r0",.literal "4"] =
      .ok (.scalar (.product .wide false .w32 8 (.register 0) (.immediate (.bits 32 4)))) := rfl
theorem wide_product_wrong_destination_rejected :
    (decodeEntryScalarOpcode env [] "mul.wide.u32"
      [.register "%r3",.register "%r0",.literal "4"]).toOption = none := rfl
theorem unsupported_64_bit_wide_product_rejected :
    (decodeEntryScalarOpcode env [] "mul.wide.u64"
      [.register "%rd2",.register "%rd0",.register "%rd1"]).toOption = none := rfl
theorem low_product_preserves_width :
    decodeEntryScalarOpcode env [] "mul.lo.u32"
      [.register "%r3",.register "%r1",.register "%r2"] =
      .ok (.scalar (.product .low false .w32 3 (.register 1) (.register 2))) := rfl
theorem high_product_preserves_signedness :
    decodeEntryScalarOpcode env [] "mul.hi.s32"
      [.register "%r3",.register "%r1",.register "%r2"] =
      .ok (.scalar (.product .high true .w32 3 (.register 1) (.register 2))) := rfl
theorem eq_predicate_destination :
    decodeEntryScalarOpcode env [] "setp.eq.u32"
      [.register "%p0",.register "%r0",.literal "0"] =
      .ok (.scalar (.compare .eq (.unsigned .w32) 12 none
        (.register 0) (.immediate (.bits 32 0)) none)) := rfl
theorem complementary_predicate_destination :
    decodeEntryScalarOpcode env [] "setp.ne.u32"
      [.pair [.register "%p0",.register "%p1"],.register "%r0",.literal "0"] =
      .ok (.scalar (.compare .ne (.unsigned .w32) 12 (some 13)
        (.register 0) (.immediate (.bits 32 0)) none)) := rfl
theorem complementary_sink_does_not_add_register :
    decodeEntryScalarOpcode env [] "setp.eq.u32"
      [.pair [.register "%p0",.sink],.register "%r0",.literal "0"] =
      .ok (.scalar (.compare .eq (.unsigned .w32) 12 none
        (.register 0) (.immediate (.bits 32 0)) none)) := rfl
theorem aliased_predicate_destinations_rejected :
    (decodeEntryScalarOpcode env [] "setp.eq.u32"
      [.pair [.register "%p0",.register "%p0"],.register "%r0",.literal "0"]).toOption = none := rfl
theorem raw_ordered_compare_rejected :
    (decodeEntryScalarOpcode env [] "setp.lt.b32"
      [.register "%p0",.register "%r0",.literal "0"]).toOption = none := rfl
theorem integer_immediate_not_floating_constant :
    (decodeEntryScalarOpcode env [] "setp.eq.f32"
      [.register "%p0",.register "%r0",.literal "0"]).toOption = none := rfl
theorem floating_register_compare_keeps_float_type :
    decodeEntryScalarOpcode env [] "setp.lt.f32"
      [.register "%p0",.register "%r0",.register "%r1"] =
      .ok (.scalar (.compare .lt (.float .f32) 12 none
        (.register 0) (.register 1) none)) := rfl
theorem branch_resolves_exact_source_label :
    decodeEntryScalarOpcode env [("JOB",7)] "bra" [.symbol "JOB"] =
      .ok (.scalar (.branch 7)) := rfl
theorem unknown_branch_label_rejected :
    (decodeEntryScalarOpcode env [] "bra" [.symbol "JOB"]).toOption = none := rfl
theorem ambiguous_branch_label_rejected :
    (decodeEntryScalarOpcode env [("JOB",7),("JOB",9)] "bra" [.symbol "JOB"]).toOption =
      none := rfl
theorem ret_exits_only_entry_decoder :
    decodeEntryScalarOpcode env [] "ret" [] = .ok (.scalar .exit) := rfl
theorem extra_return_operand_rejected :
    (decodeEntryScalarOpcode env [] "ret" [.register "%r0"]).toOption = none := rfl
theorem unsupported_saturation_not_discarded :
    (decodeEntryScalarOpcode env [] "add.sat.s32"
      [.register "%r3",.register "%r1",.register "%r2"]).toOption = none := rfl
theorem unsupported_float_arithmetic_not_integer_lowered :
    (decodeEntryScalarOpcode env [] "add.f32"
      [.register "%r3",.register "%r1",.register "%r2"]).toOption = none := rfl
theorem relocated_shared_symbol_move :
    decodeEntryScalarOpcode {env with symbols := [⟨"buffer",32,1024⟩]} [] "mov.u32"
      [.register "%r0",.symbol "buffer"] =
      .ok (.scalar (.move (.unsigned .w32) 0 (.immediate (.bits 32 1024)))) := rfl
theorem unresolved_symbol_move_rejected :
    (decodeEntryScalarOpcode env [] "mov.u32"
      [.register "%r0",.symbol "buffer"]).toOption = none := rfl
theorem malformed_integer_arity_rejected :
    (decodeEntryScalarOpcode env [] "add.u32"
      [.register "%r3",.register "%r1"]).toOption = none := rfl

theorem half_move_uses_raw_encoding :
    (decodeEntryScalarOpcode
      {env with registers := env.registers ++ [⟨"%h".toList,2,16⟩]} [] "mov.f16"
      [.register "%h0",.register "%h1"]).toOption = none := rfl

end PTX.Model.Tests.ScalarSource
