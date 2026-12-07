import Frontend.Module
namespace PTX.Model.Tests.Storage
open Source

theorem fixed_shared_extent_is_retained :
    decodeStorageDecl false [".shared",".align","16",".b8","tile","[","64","]"]=
      .ok ⟨"tile",16,.sharedCTA,some 64,none⟩ := rfl

theorem fixed_thread_local_extent_is_retained :
    decodeStorageDecl false [".local",".u32","temp"]=
      .ok ⟨"temp",4,.local,some 4,none⟩ := rfl

theorem original_external_shared_form_is_retained :
    decodeStorageDecl true [".extern",".shared",".align","128",".b8","smem","[","]"]=
      .ok ⟨"smem",128,.sharedCTA,none,none⟩ := rfl

theorem module_local_and_shared_initializer_are_explicit_errors :
    (decodeStorageDecl true [".local",".u32","temp"]).toOption.isNone=true ∧
    (decodeStorageDecl false [".shared",".u32","flag","=","1"]).toOption.isNone=true := by
  constructor <;> rfl

def storageModule (space opcode : String) : PTX.Syntax.Module :=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],[],
    [⟨"storage",[".visible",".entry","storage","(",")"],
      [.declaration [".reg",".u32","%r"],
       .declaration [space,".u32","slot"],
       .instruction none opcode [.register "%r",.address [.symbol "slot"]],
       .instruction none "ret" []]⟩]⟩

def symbols : List AddressSymbol:=[⟨"slot",32,0⟩]

theorem whole_source_shared_and_local_are_checked :
    (decodeSingleEntryModule (storageModule ".shared" "ld.shared.u32") symbols).toOption.isSome=true ∧
    (decodeSingleEntryModule (storageModule ".local" "ld.local.u32") symbols).toOption.isSome=true := by
  constructor <;> rfl

theorem whole_source_wrong_storage_space_is_rejected :
    (decodeSingleEntryModule (storageModule ".shared" "ld.local.u32") symbols).toOption.isNone=true ∧
    (decodeSingleEntryModule (storageModule ".local" "ld.shared.u32") symbols).toOption.isNone=true := by
  constructor <;> rfl

theorem body_storage_metadata_is_not_discarded :
    ((decodeSingleEntryModule (storageModule ".local" "ld.local.u32") symbols).toOption.map
      (fun checked=>checked.abi.globals.map (fun declaration=>(declaration.space,declaration.bytes))))=
      some [(.local,some 4)] := rfl

#print axioms fixed_shared_extent_is_retained
#print axioms fixed_thread_local_extent_is_retained
#print axioms original_external_shared_form_is_retained
#print axioms whole_source_shared_and_local_are_checked
#print axioms whole_source_wrong_storage_space_is_rejected
#print axioms body_storage_metadata_is_not_discarded
theorem vector_array_extent_and_default_alignment :
    decodeStorageDecl false [".shared",".v4",".u32","tile","[","2","]"]=
      .ok ⟨"tile",16,.sharedCTA,some 32,none⟩ ∧
    decodeStorageDecl false [".local",".v2",".u16","tile","[","19","]","[","19","]"]=
      .ok ⟨"tile",4,.local,some 1444,none⟩ := by
  constructor <;> rfl

theorem overwide_vector_and_predicate_storage_are_rejected :
    (decodeStorageDecl false [".shared",".v4",".f64","tile"]).toOption.isNone=true ∧
    (decodeStorageDecl false [".local",".v2",".pred","tile"]).toOption.isNone=true := by
  constructor <;> rfl

def vectorStorageModule : PTX.Syntax.Module :=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],[],
    [⟨"vector_storage",[".visible",".entry","vector_storage","(",")"],
      [.declaration [".reg",".u32","%r","<","4",">"],
       .declaration [".shared",".v4",".u32","slot"],
       .instruction none "ld.shared.v4.u32"
         [.vector [.register "%r0",.register "%r1",.register "%r2",.register "%r3"],
          .address [.symbol "slot"]],
       .instruction none "ret" []]⟩]⟩

theorem whole_source_vector_storage_is_checked :
    (decodeSingleEntryModule vectorStorageModule symbols).toOption.isSome=true := rfl

#print axioms vector_array_extent_and_default_alignment
#print axioms overwide_vector_and_predicate_storage_are_rejected
#print axioms whole_source_vector_storage_is_checked

end PTX.Model.Tests.Storage
