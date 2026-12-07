import Frontend.Module
namespace PTX.Model.Tests.ScalarRegisterTypes
open Source

def declarations : List (List String):=
  [[".reg",".u32","%u","<","4",">"],[".reg",".f32","%f","<","4",">"],
   [".reg",".b32","%b","<","4",">"],[".reg",".s64","%d","<","4",">"],
   [".reg",".pred","%p","<","2",">"]]

def check (opcode : String) (operands : List PTX.Syntax.Operand) : M Unit:=do
  let classes←declaredRegisterClasses declarations
  validateScalarInstructionRegisterTypes classes (.instruction none opcode operands)

theorem integer_arithmetic_rejects_float_family :
    (check "add.u32" [.register "%u0",.register "%f0",.literal "1"]).toOption=none := rfl

theorem float_arithmetic_rejects_integer_family :
    (check "add.f32" [.register "%f0",.register "%u0",.register "%f1"]).toOption=none := rfl

theorem raw_register_and_integer_sign_compatibility :
    (check "add.f32" [.register "%b0",.register "%f0",.literal "0f3f800000"],
     check "add.s32" [.register "%u0",.register "%b0",.literal "1"])=(.ok (),.ok ()) := rfl

theorem wide_mad_addend_uses_destination_width :
    (check "mad.wide.u32" [.register "%d0",.register "%u0",.register "%b1",.register "%d1"],
     (check "mad.wide.u32" [.register "%d0",.register "%u0",.register "%b1",.register "%u1"]).toOption)=
      (.ok (),none) := rfl

theorem shift_count_requires_integer_u32_family :
    (check "shr.u64" [.register "%d0",.register "%d1",.register "%f0"]).toOption=none := rfl

theorem compare_and_select_keep_separate_predicate_type :
    (check "setp.lt.and.f32" [.pair [.register "%p0",.register "%p1"],
        .register "%f0",.register "%b1",.negate (.register "%p1")],
     (check "selp.f32" [.register "%f0",.register "%f1",.register "%u0",.register "%p0"]).toOption)=
      (.ok (),none) := rfl

def arithmeticModule (sourceType : String) : PTX.Syntax.Module:=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],[],
    [⟨"scalar_types",[".visible",".entry","scalar_types","(",")"],
      [.declaration [".reg",".u32","%u","<","2",">"],
       .declaration [".reg",sourceType,"%a","<","2",">"],
       .instruction none "add.u32" [.register "%u0",.register "%a0",.literal "1"],
       .instruction none "ret" []]⟩]⟩

theorem whole_entry_checks_scalar_family_before_width_only_lowering :
    (decodeSingleEntryModule (arithmeticModule ".b32") []).toOption.isSome=true ∧
    (decodeSingleEntryModule (arithmeticModule ".f32") []).toOption.isNone=true := by
  constructor <;> rfl

#print axioms integer_arithmetic_rejects_float_family
#print axioms float_arithmetic_rejects_integer_family
#print axioms raw_register_and_integer_sign_compatibility
#print axioms wide_mad_addend_uses_destination_width
#print axioms shift_count_requires_integer_u32_family
#print axioms compare_and_select_keep_separate_predicate_type
#print axioms whole_entry_checks_scalar_family_before_width_only_lowering
end PTX.Model.Tests.ScalarRegisterTypes
