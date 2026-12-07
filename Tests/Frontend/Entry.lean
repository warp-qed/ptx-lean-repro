import Frontend.Entry

namespace PTX.Model.Tests.EntrySource
open Source

def entry (body : List PTX.Syntax.Statement) : PTX.Syntax.Function :=
  ⟨"sample",[".visible",".entry","sample","(",")"],body⟩
def registerDecl : PTX.Syntax.Statement := .declaration [".reg",".b32","%r0"]
def move : PTX.Syntax.Statement := .instruction none "mov.u32" [.register "%r0",.literal "7"]
def branch : PTX.Syntax.Statement := .instruction none "bra" [.symbol "DONE"]
def ret : PTX.Syntax.Statement := .instruction none "ret" []
def exampleEntry := entry [registerDecl,move,branch,.label "DONE",ret]

theorem flat_body_indexes_only_instructions :
    (indexFlatEntryBody exampleEntry.body).toOption.map (fun body => body.instructions.length) =
      some 3 := rfl
theorem flat_body_derives_label_pc :
    (indexFlatEntryBody exampleEntry.body).toOption.map FlatEntryBody.labels =
      some [("DONE",2)] := rfl
theorem flat_body_decodes_resolved_branch :
    decodeFlatEntryBody exampleEntry [] =
      .ok [⟨none,.scalar (.move (.unsigned .w32) 0 (.immediate (.bits 32 7)))⟩,
        ⟨none,.scalar (.branch 2)⟩,⟨none,.scalar .exit⟩] := rfl
theorem undefined_branch_rejected :
    (decodeFlatEntryBody (entry [registerDecl,branch,ret]) []).toOption = none := rfl
theorem duplicate_label_rejected :
    (decodeFlatEntryBody (entry [.label "DONE",.label "DONE",ret]) []).toOption = none := rfl
theorem overlapping_register_declarations_rejected :
    (decodeFlatEntryBody (entry [registerDecl,registerDecl,ret]) []).toOption = none := rfl
theorem unimplemented_nested_scope_not_flattened :
    (decodeFlatEntryBody (entry [.scope [ret]]) []).toOption = none := rfl
theorem fixed_storage_declaration_metadata_not_discarded :
    ((indexFlatEntryBody (entry [.declaration [".shared",".b32","data"],ret]).body).toOption.map
      FlatEntryBody.storage)=some [⟨"data",4,.sharedCTA,some 4,none⟩] := rfl
theorem unimplemented_directive_not_discarded :
    (decodeFlatEntryBody (entry [.directive [".pragma","unknown"],ret]) []).toOption = none := rfl
theorem device_function_return_not_thread_exit :
    (decodeFlatEntryBody ⟨"device",[".func","device","(",")"],[ret]⟩ []).toOption = none := rfl
theorem checked_program_extraction_has_source_equality :
    decodeFlatEntryBody exampleEntry [] =
      .ok (checkedDecodedProgram (decodeFlatEntryBody exampleEntry []) (by rfl)) :=
  checkedDecodedProgram_eq _ _

end PTX.Model.Tests.EntrySource
