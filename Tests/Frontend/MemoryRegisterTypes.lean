import Frontend.Module
namespace PTX.Model.Tests.MemoryRegisterTypes
open Source

def declarations : List (List String) :=
  [[".reg",".u32","%u","<","4",">"],[".reg",".b32","%b","<","4",">"],
   [".reg",".f32","%f","<","4",">"],[".reg",".s64","%s","<","4",">"]]

def address : PTX.Syntax.Operand:=.address [.register "%s0"]

def check (opcode : String) (operands : List PTX.Syntax.Operand) : M Unit := do
  let classes←declaredRegisterClasses declarations
  validateOrdinaryMemoryRegisterTypes classes (.instruction none opcode operands)

theorem width_equality_does_not_make_float_register_integer :
    (check "ld.global.u32" [.register "%f0",address]).toOption=none := rfl

theorem width_equality_does_not_make_integer_register_float :
    (check "st.global.f32" [address,.register "%u0"]).toOption=none := rfl

theorem bit_register_and_relaxed_integer_register_are_legal :
    (check "ld.global.f32" [.register "%b0",address],
     check "ld.global.u8" [.register "%s1",address])=(.ok (),.ok ()) := rfl

theorem each_vector_component_type_is_checked :
    (check "ld.global.v2.f32"
      [.vector [.register "%b0",.register "%u0"],address]).toOption=none := rfl

theorem narrower_register_is_rejected :
    (check "st.global.u64" [address,.register "%u0"]).toOption=none := rfl


def moduleWithDataType (declaredType instructionType : String) : PTX.Syntax.Module :=
  ⟨"",[[".version","8.0"],[".target","sm_80"],[".address_size","64"]],[],
    [⟨"register_types",[".visible",".entry","register_types","(",")"],
      [.declaration [".reg",declaredType,"%r","<","2",">"],
       .declaration [".reg",".b64","%rd","<","2",">"],
       .instruction none ("ld.global."++instructionType)
         [.register "%r0",.address [.register "%rd0"]],
       .instruction none "ret" []]⟩]⟩

/-- Same header, ABI, instruction and operand spelling. Only the data
register declaration changes, so rejection cannot hide an invalid fixture. -/
theorem whole_entry_preserves_memory_register_family :
    (decodeSingleEntryModule (moduleWithDataType ".b32" "u32") []).toOption.isSome=true ∧
    (decodeSingleEntryModule (moduleWithDataType ".f32" "u32") []).toOption.isNone=true := by
  constructor <;> rfl

theorem whole_entry_accepts_integer_subword_in_wide_register :
    (decodeSingleEntryModule (moduleWithDataType ".b32" "u8") []).toOption.isSome=true := rfl

#print axioms whole_entry_preserves_memory_register_family
#print axioms whole_entry_accepts_integer_subword_in_wide_register

#print axioms width_equality_does_not_make_float_register_integer
#print axioms width_equality_does_not_make_integer_register_float
#print axioms bit_register_and_relaxed_integer_register_are_legal
#print axioms each_vector_component_type_is_checked
#print axioms narrower_register_is_rejected
end PTX.Model.Tests.MemoryRegisterTypes
