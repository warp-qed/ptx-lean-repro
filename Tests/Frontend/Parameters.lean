import Frontend.Parameters

namespace PTX.Model.Tests.Parameters
open Source

def header (parameters : List String) : List String :=
  [".visible",".entry","sample","("] ++ parameters ++ [")"]
def scalar : ParameterDecl := ⟨"a",".u64",64,1,false,8,none⟩
def pointer : ParameterDecl :=
  ⟨"b",".u32",32,1,false,4,some ⟨some .global,16⟩⟩
def map : ParameterDecl := ⟨"map",".b8",8,128,true,64,none⟩

theorem scalar_parameter_width_and_storage :
    parameterDeclarations (header [".param",".u64","a"]) = .ok [scalar] := rfl
theorem pointer_alignment_is_not_storage_alignment :
    parameterDeclarations (header [".param",".u32",".ptr.global.align","16","b"]) =
      .ok [pointer] := rfl
theorem pointer_default_pointee_alignment_is_four :
    parameterDeclaration [".param",".u64",".ptr","p"] =
      .ok [⟨"p",".u64",64,1,false,8,some ⟨none,4⟩⟩] := rfl
theorem by_value_tensor_map_not_a_pointer_value :
    parameterDeclaration [".param",".align","64",".b8","map","[","128","]"] =
      .ok [map] := rfl
theorem scalar_storage_and_pointee_alignment_both_retained :
    parameterDeclaration [".param",".align","32",".u64",".ptr.global.align","16","p"] =
      .ok [⟨"p",".u64",64,1,false,32,some ⟨some .global,16⟩⟩] := rfl
theorem parameter_banks_expand_names :
    parameterDeclaration [".param",".u32","p","<","2",">"] =
      .ok [⟨"p0",".u32",32,1,false,4,none⟩,⟨"p1",".u32",32,1,false,4,none⟩] := rfl
theorem duplicate_parameter_names_rejected :
    (parameterDeclarations (header
      [".param",".u64","a",",",".param",".u32","a"])).toOption = none := rfl
theorem duplicate_bank_and_scalar_names_rejected :
    (parameterDeclarations (header
      [".param",".u32","p","<","2",">",",",".param",".u32","p1"])).toOption = none := rfl
theorem invalid_pointer_alignment_rejected :
    (parameterDeclaration [".param",".u64",".ptr.global.align","3","p"]).toOption = none := rfl
theorem zero_storage_alignment_rejected :
    (parameterDeclaration [".param",".align","0",".u64","p"]).toOption = none := rfl
theorem zero_array_extent_rejected :
    (parameterDeclaration [".param",".b8","p","[","0","]"]).toOption = none := rfl
theorem predicate_storage_rejected :
    (parameterDeclaration [".param",".pred","p"]).toOption = none := rfl
theorem invalid_pointer_width_rejected :
    (parameterDeclaration [".param",".u16",".ptr","p"]).toOption = none := rfl
theorem unknown_attribute_rejected :
    (parameterDeclaration [".param",".u64",".unknown","p"]).toOption = none := rfl
theorem unterminated_parameter_list_rejected :
    (parameterDeclarations [".entry","k","(",".param",".u64","p"]).toOption = none := rfl
theorem device_function_header_not_entry_parameter_header :
    (parameterDeclarations [".func","k","(",".param",".u64","p",")"]).toOption = none := rfl

def canonical : ParameterLayout := ⟨[⟨scalar,0⟩,⟨map,64⟩],192,64⟩
def alternative : ParameterLayout := ⟨[⟨scalar,16⟩,⟨map,128⟩],256,64⟩

theorem canonical_layout_is_a_witness :
    canonicalParameterLayout [scalar,map] .b64 = .ok canonical := rfl
theorem canonical_layout_valid :
    canonical.validFor [scalar,map] .b64 = true := rfl
theorem different_valid_placement_not_excluded :
    alternative.validFor [scalar,map] .b64 = true := rfl
theorem overlap_rejected :
    ({canonical with slots := [⟨scalar,64⟩,⟨map,64⟩]} :
      ParameterLayout).validFor [scalar,map] .b64 = false := rfl
theorem misplaced_alignment_rejected :
    ({canonical with slots := [⟨scalar,0⟩,⟨map,16⟩]} :
      ParameterLayout).validFor [scalar,map] .b64 = false := rfl
theorem absent_parameter_slot_rejected :
    ({canonical with slots := [⟨scalar,0⟩]} :
      ParameterLayout).validFor [scalar,map] .b64 = false := rfl
theorem declared_order_and_identity_checked :
    canonical.validFor [map,scalar] .b64 = false := rfl
theorem frame_extent_checked :
    ({canonical with bytes := 128} : ParameterLayout).validFor [scalar,map] .b64 = false := rfl
theorem explicit_parameter_symbols_preserve_chosen_placement :
    alternative.explicitParamSymbols .b64 =
      [⟨"a",64,16⟩,⟨"map",64,128⟩] := rfl
theorem address_width_overflow_rejected :
    (canonicalParameterLayout [⟨"huge",".b8",8,4294967297,true,1,none⟩] .b32).toOption =
      none := rfl
theorem invalid_hand_constructed_declaration_rejected :
    (canonicalParameterLayout [{scalar with width := 9}] .b64).toOption = none := rfl

end PTX.Model.Tests.Parameters
