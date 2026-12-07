import Frontend.Module
namespace PTX.Model.Tests.RealConversionFrontend
open Source
def conversionModule (opcode destinationType sourceType : String)
    (source : PTX.Syntax.Operand:=.register "%s") : PTX.Syntax.Module:=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],[],
    [⟨"conversion_entry",[".visible",".entry","conversion_entry","(",")"],
      [.declaration [".reg",destinationType,"%d"],
       .declaration [".reg",sourceType,"%s"],
       .instruction none opcode [.register "%d",source],
       .instruction none "ret" []]⟩]⟩

theorem whole_entry_widening_and_narrowing_use_actual_float_decoder :
    (decodeSingleEntryModule (conversionModule "cvt.f32.f16" ".f32" ".b16") []).toOption.isSome=true ∧
    (decodeSingleEntryModule (conversionModule "cvt.rn.f16.f32" ".b16" ".f32") []).toOption.isSome=true := by
  constructor <;> rfl

theorem literal_input_is_parsed_as_the_source_format :
    (decodeSingleEntryModule (conversionModule "cvt.f64.f32" ".f64" ".f32"
      (.literal "0f3f800000")) []).toOption.isSome=true := rfl

theorem float_conversion_checks_register_family_with_rounding :
    (decodeSingleEntryModule (conversionModule "cvt.rn.f32.f64" ".u32" ".f64") []).toOption.isNone=true ∧
    (decodeSingleEntryModule (conversionModule "cvt.f32.f16" ".f32" ".u16") []).toOption.isNone=true := by
  constructor <;> rfl

theorem unsupported_modifiers_do_not_disappear :
    (decodeSingleEntryModule (conversionModule "cvt.rni.f32.f32" ".f32" ".f32") []).toOption.isNone=true ∧
    (decodeSingleEntryModule (conversionModule "cvt.ftz.f32.f16" ".f32" ".b16") []).toOption.isNone=true ∧
    (decodeSingleEntryModule (conversionModule "cvt.sat.f16.f32" ".b16" ".f32") []).toOption.isNone=true := by
  constructor
  · rfl
  constructor <;> rfl

theorem existing_integer_conversion_keeps_its_path :
    (decodeSingleEntryModule (conversionModule "cvt.u64.u32" ".b64" ".u32") []).toOption.isSome=true := rfl

#print axioms whole_entry_widening_and_narrowing_use_actual_float_decoder
#print axioms literal_input_is_parsed_as_the_source_format
#print axioms float_conversion_checks_register_family_with_rounding
#print axioms unsupported_modifiers_do_not_disappear
#print axioms existing_integer_conversion_keeps_its_path
end PTX.Model.Tests.RealConversionFrontend
