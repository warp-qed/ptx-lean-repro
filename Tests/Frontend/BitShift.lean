import Frontend.Entry
namespace PTX.Model.Tests.BitShiftSource
open Source
def env : OperandEnvironment :=
  ⟨[⟨"%r".toList,3,32⟩,⟨"%rd".toList,2,64⟩],[]⟩
theorem lane_mask_decodes :
    decodeEntryOpcode env [] "and.b32" [.register "%r0",.register "%r1",.literal "31"]=
      .ok (.scalar (.integerBinary .bitAnd false .w32 0 (.register 1) (.immediate (.bits 32 31)))) := rfl
theorem address_shift_decodes_with_32_bit_count :
    decodeEntryOpcode env [] "shl.b64" [.register "%rd0",.register "%rd1",.register "%r2"]=
      .ok (.scalar (.shift true false .w64 3 (.register 4) (.register 2))) := rfl
theorem warp_rank_shift_decodes :
    decodeEntryOpcode env [] "shr.u32" [.register "%r0",.register "%r1",.literal "5"]=
      .ok (.scalar (.shift false false .w32 0 (.register 1) (.immediate (.bits 32 5)))) := rfl
theorem signed_right_shift_retains_sign :
    decodeEntryOpcode env [] "shr.s32" [.register "%r0",.register "%r1",.literal "5"]=
      .ok (.scalar (.shift false true .w32 0 (.register 1) (.immediate (.bits 32 5)))) := rfl
theorem left_shift_integer_suffix_rejected :
    (decodeEntryOpcode env [] "shl.u32" [.register "%r0",.register "%r1",.literal "5"]).toOption=none := rfl
theorem wide_shift_count_register_rejected :
    (decodeEntryOpcode env [] "shl.b64" [.register "%rd0",.register "%rd1",.register "%rd0"]).toOption=none := rfl
#print axioms lane_mask_decodes
#print axioms address_shift_decodes_with_32_bit_count
#print axioms warp_rank_shift_decodes
#print axioms signed_right_shift_retains_sign
#print axioms left_shift_integer_suffix_rejected
#print axioms wide_shift_count_register_rejected
end PTX.Model.Tests.BitShiftSource
