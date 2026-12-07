import Frontend.Module
namespace PTX.Model.Tests.CollectiveRegisterTypes
open Source
def tuple (name : String) (count : Nat) : PTX.Syntax.Operand:=
  .vector ((List.range count).map (fun index=>.register (name++toString index)))
def sourceModule (destinationType : String) (matrix : Bool) : PTX.Syntax.Module:=
  ⟨"",[[".version","8.0"],[".target",if matrix then "sm_80" else "sm_90a"],[".address_size","64"]],[],
    [⟨"matrix_types",[".visible",".entry","matrix_types","(",")"],
      [.declaration [".reg",destinationType,"%d","<","4",">"],
       .declaration [".reg",".b32","%a","<","4",">"],
       .declaration [".reg",".b32","%b","<","2",">"],
       .declaration [".reg",".f32","%c","<","4",">"],
       .declaration [".reg",".b64","%desc","<","2",">"],
       if matrix then
         .instruction none "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32"
           [tuple "%d" 4,tuple "%a" 4,tuple "%b" 2,tuple "%c" 4]
       else .instruction none "wgmma.mma_async.sync.aligned.m64n8k16.f32.f16.f16"
         [tuple "%d" 4,.register "%desc0",.register "%desc1",
           .literal "0",.literal "1",.literal "1",.literal "0",.literal "0"],
       .instruction none "ret" []]⟩]⟩

theorem whole_entry_mma_float_destination_is_not_an_integer_declaration :
    (decodeSingleEntryModule (sourceModule ".f32" true) []).toOption.isSome=true ∧
    (decodeSingleEntryModule (sourceModule ".u32" true) []).toOption.isNone=true ∧
    (decodeSingleEntryModule (sourceModule ".b32" true) []).toOption.isSome=true := by
  constructor
  · rfl
  constructor <;> rfl

theorem whole_entry_wgmma_float_destination_is_not_an_integer_declaration :
    (decodeSingleEntryModule (sourceModule ".f32" false) []).toOption.isSome=true ∧
    (decodeSingleEntryModule (sourceModule ".u32" false) []).toOption.isNone=true := by
  constructor <;> rfl

def declarations : List (List String):=
  [[".reg",".b32","%a","<","4",">"],[".reg",".u32","%u","<","4",">"],
   [".reg",".b64","%p","<","2",">"],[".reg",".f64","%fp","<","2",">"]]
def check (opcode : String) (operands : List PTX.Syntax.Operand) : M Unit:=do
  let classes←declaredRegisterClasses declarations
  validateCollectiveRegisterTypes classes (.instruction none opcode operands)

theorem mma_accumulator_uses_f32_type_separately_from_packed_inputs :
    (check "mma.sync.aligned.m16n8k16.row.col.f32.f16.f16.f32"
      [tuple "%a" 4,tuple "%a" 4,tuple "%a" 2,tuple "%u" 4]).toOption=none := rfl

theorem ldmatrix_address_uses_integer_address_family :
    (check "ldmatrix.sync.aligned.m8n8.x4.shared.b16"
      [tuple "%a" 4,.address [.register "%p0"]],
     (check "ldmatrix.sync.aligned.m8n8.x4.shared.b16"
      [tuple "%a" 4,.address [.register "%fp0"]]).toOption)=(.ok (),none) := rfl

def halfRegisterModule (type : String) : PTX.Syntax.Module:=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],[],
    [⟨"half_decl",[".visible",".entry","half_decl","(",")"],
      [.declaration [".reg",type,"%h"],
       .instruction none "mov.b16" [.register "%h",.literal "0"],
       .instruction none "ret" []]⟩]⟩

theorem alternate_bf16_format_is_not_a_fundamental_register_declaration :
    (decodeSingleEntryModule (halfRegisterModule ".b16") []).toOption.isSome=true ∧
    (decodeSingleEntryModule (halfRegisterModule ".bf16") []).toOption.isNone=true := by
  constructor <;> rfl

#print axioms alternate_bf16_format_is_not_a_fundamental_register_declaration

#print axioms whole_entry_mma_float_destination_is_not_an_integer_declaration
#print axioms whole_entry_wgmma_float_destination_is_not_an_integer_declaration
#print axioms mma_accumulator_uses_f32_type_separately_from_packed_inputs
#print axioms ldmatrix_address_uses_integer_address_family
end PTX.Model.Tests.CollectiveRegisterTypes
