import Tests.Frontend.StorageSource
import Frontend.ModuleInitialization

namespace PTX.Model.Tests.StorageText

def symbols : List PTX.Model.Source.AddressSymbol :=
  [⟨"Data",64,0⟩,⟨"Bias",64,16⟩,⟨"Shared",32,0⟩,⟨"Local",32,0⟩]

def memory : MemoryEnvironment :=
  ⟨⟨⟨.b64,.b64,.b64,.b32,.b32,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .global 0=>if address.offset.toNat<16 then some ⟨0,address.offset.toNat⟩ else none
    | .constant 0=>if 16≤address.offset.toNat ∧ address.offset.toNat<20 then
        some ⟨1,address.offset.toNat-16⟩ else none
    | .shared _=>if address.offset.toNat<16 then some ⟨2,address.offset.toNat⟩ else none
    | .local _=>if address.offset.toNat<4 then some ⟨3,address.offset.toNat⟩ else none
    | _=>none,fun _=>none⟩

theorem actual_text_whole_entry_preserves_object_spaces_sizes_and_alignment :
    (PTX.Model.Source.decodeSingleEntryModule Source.module symbols {}).map
      (fun checked=>checked.abi.globals.map fun declaration=>
        (declaration.name,declaration.space,declaration.bytes,declaration.alignment))=
      .ok [("Data",AddressSpace.global,some 16,16),
           ("Bias",.constant,some 4,4),
           ("Shared",.sharedCTA,some 16,16),
           ("Local",.local,some 4,4)] := rfl

theorem actual_text_module_loading_preserves_nested_row_and_padding :
    ((PTX.Model.Source.decodeSourceModuleInitialMemory Source.module symbols {} 0 memory
      (fun _=>.bits 99)).toOption.map (fun initial=>initial ⟨0,8⟩))=some (.bits 3) ∧
    ((PTX.Model.Source.decodeSourceModuleInitialMemory Source.module symbols {} 0 memory
      (fun _=>.bits 99)).toOption.map (fun initial=>initial ⟨0,12⟩))=some (.bits 0) := by
  constructor <;> rfl

#print axioms actual_text_whole_entry_preserves_object_spaces_sizes_and_alignment
#print axioms actual_text_module_loading_preserves_nested_row_and_padding

end PTX.Model.Tests.StorageText
