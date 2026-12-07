import Frontend.ModuleInitialization

namespace PTX.Model.Tests.ModuleInitialization
open Source

def geometry : LaunchGeometry:=⟨⟨0,0⟩,⟨1,1,1⟩,⟨1,1,1⟩,⟨1,1,1⟩⟩

def source (declarations : List (List String)) (load : String := "ld.global.u32") : PTX.Syntax.Module:=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],declarations,
    [⟨"static_data",[".visible",".entry","static_data","(",")"],
      [.declaration [".reg",(if load="ld.const.f64" then ".b64" else ".b32"),"%r"],
       .instruction none load [.register "%r",.address [.symbol "data"]],
       .instruction none "ret" []]⟩]⟩

def symbols : List AddressSymbol:=[⟨"data",64,0⟩]

def memory : MemoryEnvironment:=
  ⟨⟨⟨.b64,.b64,.b64,.b32,.b32,.b64⟩,[]⟩,fun address=>
    match address.space with
    | .global 0=>if address.offset.toNat<64 then some ⟨7,address.offset.toNat⟩ else none
    | .constant 0=>if address.offset.toNat<64 then some ⟨8,address.offset.toNat⟩ else none
    | _=>none,fun _=>none⟩

def before : InitialMemory:=fun _=>.bits 99

noncomputable def loadedByte (declarations : List (List String)) (byte : PhysicalByte)
    (load : String := "ld.global.u32") : Option SymbolicByte:=
  (decodeSourceModuleInitialMemory (source declarations load) symbols {} 0 memory before).toOption.map
    (fun initial=>initial byte)

theorem defined_global_default_zero_external_remains_runtime_data :
    loadedByte [[".global",".u32","data"]] ⟨7,0⟩=some (.bits 0) ∧
    loadedByte [[".extern",".global",".u32","data"]] ⟨7,0⟩=some (.bits 99) := by
  constructor <;> rfl

theorem explicit_integer_initializer_uses_little_endian_bytes :
    loadedByte [[".global",".u32","data","=","0x12345678"]] ⟨7,0⟩=some (.bits 0x78) ∧
    loadedByte [[".global",".u32","data","=","0x12345678"]] ⟨7,3⟩=some (.bits 0x12) := by
  constructor <;> rfl

def rows : List (List String):=
  [[".global",".s32","data","[","3","]","[","2","]","=",
    "{","{","1",",","2","}",",","{","3","}","}"]]

theorem partial_inner_rows_preserve_row_stride_and_zero_padding :
    loadedByte rows ⟨7,8⟩=some (.bits 3) ∧
    loadedByte rows ⟨7,12⟩=some (.bits 0) ∧
    loadedByte rows ⟨7,16⟩=some (.bits 0) := by
  constructor
  · rfl
  · constructor <;> rfl

theorem unsized_first_dimension_is_inferred_for_constant_storage :
    loadedByte [[".const",".u32","data","[","]","=","{","2",",","3",",","5","}"]]
      ⟨8,8⟩ "ld.const.u32"=some (.bits 5) := rfl

theorem vector_components_and_signed_values_are_encoded :
    loadedByte [[".global",".v2",".s16","data","=","{","-","1",",","2","}"]]
      ⟨7,0⟩=some (.bits 255) ∧
    loadedByte [[".global",".v2",".s16","data","=","{","-","1",",","2","}"]]
      ⟨7,2⟩=some (.bits 2) := by
  constructor <;> rfl

theorem kernel_launch_keeps_modified_global_instead_of_reinitializing :
    ((decodeSourceLaunch (source [[".global",".u32","data","=","1"]]) symbols {}
      geometry { signedDivisionRounding:=.towardZero } memory (fun _=>.bits 9)).toOption.map
        (fun launched=>launched.initial ⟨7,0⟩))=some (.bits 9) := rfl

theorem initializer_form_boundaries_are_explicit :
    (decodeStorageDecl true [".extern",".global",".u32","data","=","1"]).toOption.isNone=true ∧
    (decodeStorageDecl false [".shared",".u32","data","=","1"]).toOption.isNone=true ∧
    (decodeStorageDecl true [".global",".f16","data","=","0"]).toOption.isNone=true ∧
    (decodeStorageDecl true [".global",".f32","data","=","1"]).toOption.isNone=true := by
  constructor
  · rfl
  · constructor
    · rfl
    · constructor <;> rfl

#print axioms defined_global_default_zero_external_remains_runtime_data
#print axioms explicit_integer_initializer_uses_little_endian_bytes
#print axioms partial_inner_rows_preserve_row_stride_and_zero_padding
#print axioms unsized_first_dimension_is_inferred_for_constant_storage
#print axioms vector_components_and_signed_values_are_encoded
#print axioms kernel_launch_keeps_modified_global_instead_of_reinitializing
#print axioms initializer_form_boundaries_are_explicit

def moduleHeader : PTXModuleHeader :=
  (decodeModuleHeader [[".version","8.0"],[".target","sm_80"],[".address_size","64"]]).toOption.get (by decide)

def float32Storage : List StorageDecl :=
  [⟨"data",4,.constant,some 4,some ⟨(List.finRange 4).map fun index=>
    (index.val,StorageInitializerByte.real .f32 1 index)⟩⟩]

def float64Storage : List StorageDecl :=
  [⟨"data",8,.constant,some 8,some ⟨(List.finRange 8).map fun index=>
    (index.val,StorageInitializerByte.real .f64 2 index)⟩⟩]

theorem finite_float_initialization_uses_existing_exact_real_fragments :
    loadedByte [[".const",".f32","data","=","0f3f800000"]] ⟨8,0⟩ "ld.const.f32"=
      some (realBytes .f32 1 ⟨0,by decide⟩) ∧
    loadedByte [[".const",".f64","data","=","0d4000000000000000"]] ⟨8,7⟩ "ld.const.f64"=
      some (realBytes .f64 2 ⟨7,by decide⟩) := by
  have hex32 : hexadecimalRealLiteral .f32 "0f3f800000"=.ok 1 := by
    change finiteBinaryLiteral 8 23 127 0x3f800000=.ok 1
    norm_num [finiteBinaryLiteral,pure,Except.pure]
  have hex64 : hexadecimalRealLiteral .f64 "0d4000000000000000"=.ok 2 := by
    change finiteBinaryLiteral 11 52 1023 0x4000000000000000=.ok 2
    norm_num [finiteBinaryLiteral,pure,Except.pure]
  have scalar32 : storageInitializerScalar ".f32" 4 "0f3f800000"=
      .ok ((List.finRange 4).map (fun index=>StorageInitializerByte.real .f32 1 index)) := by
    change (do let value←hexadecimalRealLiteral .f32 "0f3f800000"
               pure ((List.finRange 4).map (fun index=>StorageInitializerByte.real .f32 value index)))=_
    rw [hex32]
    rfl
  have scalar64 : storageInitializerScalar ".f64" 8 "0d4000000000000000"=
      .ok ((List.finRange 8).map (fun index=>StorageInitializerByte.real .f64 2 index)) := by
    change (do let value←hexadecimalRealLiteral .f64 "0d4000000000000000"
               pure ((List.finRange 8).map (fun index=>StorageInitializerByte.real .f64 value index)))=_
    rw [hex64]
    rfl
  have declaration32 : decodeStorageDecl true [".const",".f32","data","=","0f3f800000"]=
      .ok (float32Storage[0]'(by decide)) := by
    change (do let values←storageInitializerScalar ".f32" 4 "0f3f800000"
               pure (⟨"data",4,.constant,some 4,some ⟨(values.zipIdx).map (fun (value,index)=>(index,value))⟩⟩ : StorageDecl))=_
    rw [scalar32]
    rfl
  have declaration64 : decodeStorageDecl true [".const",".f64","data","=","0d4000000000000000"]=
      .ok (float64Storage[0]'(by decide)) := by
    change (do let values←storageInitializerScalar ".f64" 8 "0d4000000000000000"
               pure (⟨"data",8,.constant,some 8,some ⟨(values.zipIdx).map (fun (value,index)=>(index,value))⟩⟩ : StorageDecl))=_
    rw [scalar64]
    rfl
  have globals32 : decodeModuleGlobals [[".const",".f32","data","=","0f3f800000"]]=.ok float32Storage := by
    simp only [decodeModuleGlobals,List.mapM_cons,List.mapM_nil,declaration32,bind,Except.bind,pure,Except.pure]
    rfl
  have globals64 : decodeModuleGlobals [[".const",".f64","data","=","0d4000000000000000"]]=.ok float64Storage := by
    simp only [decodeModuleGlobals,List.mapM_cons,List.mapM_nil,declaration64,bind,Except.bind,pure,Except.pure]
    rfl
  have parsed32 : decodeSourceModuleStorage
      (source [[".const",".f32","data","=","0f3f800000"]] "ld.const.f32") symbols {}=
        .ok (moduleHeader,float32Storage) := by
    simp only [decodeSourceModuleStorage,decodeSingleEntryModule,source]
    rw [globals32]
    rfl
  have parsed64 : decodeSourceModuleStorage
      (source [[".const",".f64","data","=","0d4000000000000000"]] "ld.const.f64") symbols {}=
        .ok (moduleHeader,float64Storage) := by
    simp only [decodeSourceModuleStorage,decodeSingleEntryModule,source]
    rw [globals64]
    rfl
  constructor
  · simp only [loadedByte,decodeSourceModuleInitialMemory,parsed32,bind,Except.bind]
    change some (realBytes .f32 ((1:ℚ):ℝ) ⟨0,by decide⟩)=_
    norm_num
  · simp only [loadedByte,decodeSourceModuleInitialMemory,parsed64,bind,Except.bind]
    change some (realBytes .f64 ((2:ℚ):ℝ) ⟨7,by decide⟩)=_
    norm_num

#print axioms finite_float_initialization_uses_existing_exact_real_fragments

def addressSource (space opcode : String) : PTX.Syntax.Module :=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],
    [[space,".u32","data"]],
    [⟨"storage_address",[".visible",".entry","storage_address","(",")"],
      [.declaration [".reg",".b64","%rd"],
       .instruction none opcode [.register "%rd",.symbol "data"],
       .instruction none "ret" []]⟩]⟩

theorem named_global_constant_addresses_keep_their_declared_space :
    (decodeSingleEntryModule (addressSource ".global" "cvta.global.u64") symbols {}).toOption.isSome=true ∧
    (decodeSingleEntryModule (addressSource ".const" "cvta.const.u64") symbols {}).toOption.isSome=true ∧
    (decodeSingleEntryModule (addressSource ".const" "cvta.global.u64") symbols {}).toOption.isNone=true ∧
    (decodeSingleEntryModule (addressSource ".global" "cvta.const.u64") symbols {}).toOption.isNone=true := by
  constructor
  · rfl
  · constructor
    · rfl
    · constructor <;> rfl

#print axioms named_global_constant_addresses_keep_their_declared_space

def unusedDefinedModule : PTX.Syntax.Module :=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],
    [[".global",".u32","unused"]],
    [⟨"no_access",[".visible",".entry","no_access","(",")"],
      [.instruction none "ret" []]⟩]⟩

/-- An initializer cannot disappear merely because no instruction spells the
object's name: a later runtime pointer could still refer to that object. -/
theorem module_loading_requires_addresses_for_all_defined_data :
    decodeSourceModuleInitialMemory unusedDefinedModule [] {} 0 memory before=
      .error "missing module initialization relocation unused" := rfl

#print axioms module_loading_requires_addresses_for_all_defined_data

end PTX.Model.Tests.ModuleInitialization
