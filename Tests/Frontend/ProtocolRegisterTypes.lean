import Frontend.Module
namespace PTX.Model.Tests.ProtocolRegisterTypes
open Source

def sourceModule (addressType countType : String) (opcode : String)
    (operands : List PTX.Syntax.Operand) : PTX.Syntax.Module :=
  ⟨"",[[".version","8.6"],[".target","sm_90a"],[".address_size","64"]],[],
    [⟨"protocol_types",[".visible",".entry","protocol_types","(",")"],
      [.declaration [".reg",addressType,"%a","<","3",">"],
       .declaration [".reg",countType,"%n","<","4",">"],
       .declaration [".reg",".b32","%d","<","2",">"],
       .declaration [".reg",".b64","%s"],
       .declaration [".reg",".pred","%p"],
       .instruction none opcode operands,.instruction none "ret" []]⟩]⟩

noncomputable def accepted (addressType countType opcode : String)
    (operands : List PTX.Syntax.Operand) : Bool :=
  (decodeSingleEntryModule (sourceModule addressType countType opcode operands) []).toOption.isSome

theorem full_cta_barrier_resource_uses_integer_count_family :
    accepted ".b64" ".u32" "bar.sync" [.register "%n0"]=true ∧
    accepted ".b64" ".f32" "bar.sync" [.register "%n0"]=false := by
  constructor <;> rfl

theorem shuffle_count_family_is_separate_from_bit_word_data :
    accepted ".b64" ".u32" "shfl.sync.idx.b32"
      [.pair [.register "%d0",.register "%p"],.register "%d1",
        .register "%n0",.literal "31",.literal "4294967295"]=true ∧
    accepted ".b64" ".f32" "shfl.sync.idx.b32"
      [.pair [.register "%d0",.register "%p"],.register "%d1",
        .register "%n0",.literal "31",.literal "4294967295"]=false := by
  constructor <;> rfl

theorem mbarrier_address_and_count_are_checked_independently :
    accepted ".b64" ".u32" "mbarrier.init.shared.b64"
      [.address [.register "%a0"],.register "%n0"]=true ∧
    accepted ".f64" ".u32" "mbarrier.init.shared.b64"
      [.address [.register "%a0"],.register "%n0"]=false ∧
    accepted ".b64" ".f32" "mbarrier.init.shared.b64"
      [.address [.register "%a0"],.register "%n0"]=false := by
  constructor
  · rfl
  constructor <;> rfl

theorem parity_and_hint_keep_unsigned_numeric_operand_types :
    accepted ".b64" ".u32" "mbarrier.try_wait.parity.shared.b64"
      [.register "%p",.address [.register "%a0"],.register "%n0",.literal "16"]=true ∧
    accepted ".b64" ".f32" "mbarrier.try_wait.parity.shared.b64"
      [.register "%p",.address [.register "%a0"],.register "%n0",.literal "16"]=false := by
  constructor <;> rfl

theorem ordinary_copy_and_bulk_addresses_do_not_accept_float_registers :
    accepted ".b64" ".u32" "cp.async.ca.shared.global"
      [.address [.register "%a0"],.address [.register "%a1"],.literal "16"]=true ∧
    accepted ".f64" ".u32" "cp.async.ca.shared.global"
      [.address [.register "%a0"],.address [.register "%a1"],.literal "16"]=false ∧
    accepted ".b64" ".u32" "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes"
      [.address [.register "%a0"],.address [.register "%a1"],.register "%n0",
        .address [.register "%a2"]]=true ∧
    accepted ".b64" ".f32" "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes"
      [.address [.register "%a0"],.address [.register "%a1"],.register "%n0",
        .address [.register "%a2"]]=false := by
  constructor
  · rfl
  constructor
  · rfl
  constructor <;> rfl

#print axioms full_cta_barrier_resource_uses_integer_count_family
#print axioms shuffle_count_family_is_separate_from_bit_word_data
#print axioms mbarrier_address_and_count_are_checked_independently
#print axioms parity_and_hint_keep_unsigned_numeric_operand_types
#print axioms ordinary_copy_and_bulk_addresses_do_not_accept_float_registers
end PTX.Model.Tests.ProtocolRegisterTypes
