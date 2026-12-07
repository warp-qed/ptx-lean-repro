import Frontend.Module
namespace PTX.Model.Tests.AddressConversionFrontend
open Source

def declarations : List (List String):=
  [[".reg",".b64","%r","<","4",">"]]
def env : OperandEnvironment:=
  ⟨[⟨"%r".toList,4,64⟩],[⟨"As",64,128⟩]⟩

theorem source_retains_direction_and_shared_offset :
    (decodeAddressConversionOpcode env "cvta.shared.u64"
      [.register "%r0",.offset "+" (.symbol "As") (.literal "16")]).toOption.isSome=true ∧
    (decodeAddressConversionOpcode env "cvta.to.shared.u64"
      [.register "%r0",.register "%r1"]).toOption.isSome=true := by
  constructor <;> rfl

theorem generic_source_requires_register_and_unknown_spaces_fail :
    (decodeAddressConversionOpcode env "cvta.to.shared.u64"
      [.register "%r0",.symbol "As"]).toOption.isNone=true ∧
    (decodeAddressConversionOpcode env "cvta.shared::cluster.u64"
      [.register "%r0",.register "%r1"]).toOption.isNone=true := by
  constructor <;> rfl

def cvtaModule (version opcode : String) (sharedSymbol : Bool) : PTX.Syntax.Module:=
  ⟨"",[[".version",version],[".target","sm_70"],[".address_size","64"]],
   if sharedSymbol then [[".extern",".shared",".align","16",".b8","As","[","]"]] else [],
   [⟨"cvta_entry",[".visible",".entry","cvta_entry","(",")"],
     [.declaration [".reg",".b64","%r","<","4",">"],
      .instruction none opcode [.register "%r0",
        if sharedSymbol then .offset "+" (.symbol "As") (.literal "16")
          else .register "%r1"],
      .instruction none "ret" []]⟩]⟩

theorem whole_module_ordinary_cvta_is_not_subject_to_param_version_requirement :
    (decodeSingleEntryModule (cvtaModule "6.0" "cvta.to.global.u64" false) []).toOption.isSome=true ∧
    (decodeSingleEntryModule (cvtaModule "6.0" "cvta.to.param.u64" false) []).toOption.isNone=true := by
  constructor <;> rfl

theorem whole_module_storage_symbol_kind_and_offset_are_checked :
    (decodeSingleEntryModule (cvtaModule "8.0" "cvta.shared.u64" true)
      [⟨"As",64,128⟩]).toOption.isSome=true ∧
    (decodeSingleEntryModule (cvtaModule "8.0" "cvta.param.u64" true)
      [⟨"As",64,128⟩]).toOption.isNone=true := by
  constructor <;> rfl

#print axioms source_retains_direction_and_shared_offset
#print axioms generic_source_requires_register_and_unknown_spaces_fail
#print axioms whole_module_ordinary_cvta_is_not_subject_to_param_version_requirement
#print axioms whole_module_storage_symbol_kind_and_offset_are_checked
end PTX.Model.Tests.AddressConversionFrontend
