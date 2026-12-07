import Frontend.Module
namespace PTX.Model.Tests.OperandRegisterTypes
open Source

def declarations : List (List String):=
  [[".reg",".u32","%u","<","4",">"],[".reg",".b32","%b","<","4",">"],
   [".reg",".f32","%f","<","4",">"],[".reg",".b64","%d","<","4",">"],
   [".reg",".f64","%fd","<","4",">"]]

def check (opcode : String) (operands : List PTX.Syntax.Operand) : M Unit:=do
  let classes←declaredRegisterClasses declarations
  validateMemoryOperandRegisterTypes classes (.instruction none opcode operands)

theorem ordinary_address_does_not_accept_float_declaration :
    (check "ld.global.u32" [.register "%u0",.address [.register "%fd0"]]).toOption=none := rfl

theorem atomic_cas_checks_replacement_family :
    (check "atom.global.cas.b32" [.register "%b0",.address [.register "%d0"],
       .register "%b1",.register "%f0"],
     (check "atom.global.add.u32" [.register "%u0",.address [.register "%d0"],
       .register "%f0"]).toOption)=(.ok (),none) := rfl

theorem atomic_sink_keeps_real_integer_source_checks :
    check "atom.global.add.u32" [.sink,.address [.register "%d0"],.register "%u0"]=
      .ok () := rfl

def operationModule (addressType : String) (opcode : String)
    (operands : List PTX.Syntax.Operand) : PTX.Syntax.Module:=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],[],
    [⟨"operand_types",[".visible",".entry","operand_types","(",")"],
      [.declaration [".reg",".b32","%r","<","4",">"],
       .declaration [".reg",addressType,"%a","<","2",">"],
       .instruction none opcode operands,.instruction none "ret" []]⟩]⟩

theorem whole_entry_address_declaration_is_checked :
    (decodeSingleEntryModule (operationModule ".b64" "ld.global.u32"
      [.register "%r0",.address [.register "%a0"]]) []).toOption.isSome=true ∧
    (decodeSingleEntryModule (operationModule ".f64" "ld.global.u32"
      [.register "%r0",.address [.register "%a0"]]) []).toOption.isNone=true := by
  constructor <;> rfl

theorem signed_integer_unary_and_bitnot_reach_actual_decoder :
    (decodeSingleEntryModule (operationModule ".b64" "neg.s32"
        [.register "%r0",.register "%r1"]) []).toOption.isSome=true ∧
    (decodeSingleEntryModule (operationModule ".b64" "abs.s32"
        [.register "%r0",.register "%r1"]) []).toOption.isSome=true ∧
    (decodeSingleEntryModule (operationModule ".b64" "not.b32"
        [.register "%r0",.register "%r1"]) []).toOption.isSome=true := by
  constructor
  · rfl
  constructor <;> rfl

theorem unsigned_neg_is_not_silently_signed :
    (decodeSingleEntryModule (operationModule ".b64" "neg.u32"
      [.register "%r0",.register "%r1"]) []).toOption.isNone=true := rfl

#print axioms ordinary_address_does_not_accept_float_declaration
#print axioms atomic_cas_checks_replacement_family
#print axioms atomic_sink_keeps_real_integer_source_checks
#print axioms whole_entry_address_declaration_is_checked
#print axioms signed_integer_unary_and_bitnot_reach_actual_decoder
#print axioms unsigned_neg_is_not_silently_signed
end PTX.Model.Tests.OperandRegisterTypes
