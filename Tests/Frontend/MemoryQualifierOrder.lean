import Frontend

namespace PTX.Model.Tests.MemoryQualifierOrder
open Source

/-- These equations quantify the actual operand environment and operands:
the spelling selects the identical Opcode, not a second memory evaluator. -/
theorem state_first_relaxed_load (env : OperandEnvironment)
    (operands : List PTX.Syntax.Operand) :
    decodeEntryOpcode env [] "ld.global.relaxed.gpu.u32" operands =
      decodeEntryOpcode env [] "ld.relaxed.gpu.global.u32" operands := by
  have leftTokens : opcodeTokens "ld.global.relaxed.gpu.u32" =
      ["ld","global","relaxed","gpu","u32"] := rfl
  have rightTokens : opcodeTokens "ld.relaxed.gpu.global.u32" =
      ["ld","relaxed","gpu","global","u32"] := rfl
  have qualifiers : ordinaryQualifiers true ["global","relaxed","gpu","u32"] =
      ordinaryQualifiers true ["relaxed","gpu","global","u32"] := rfl
  rcases operands with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩ <;>
    simp [decodeEntryOpcode,decodeEntryOrdinaryMemory,leftTokens,rightTokens,
    ordinaryVectorSuffix,qualifiers]

theorem state_first_acquire_load (env : OperandEnvironment)
    (operands : List PTX.Syntax.Operand) :
    decodeEntryOpcode env [] "ld.shared.acquire.gpu.u32" operands =
      decodeEntryOpcode env [] "ld.acquire.gpu.shared.u32" operands := by
  have leftTokens : opcodeTokens "ld.shared.acquire.gpu.u32" =
      ["ld","shared","acquire","gpu","u32"] := rfl
  have rightTokens : opcodeTokens "ld.acquire.gpu.shared.u32" =
      ["ld","acquire","gpu","shared","u32"] := rfl
  have qualifiers : ordinaryQualifiers true ["shared","acquire","gpu","u32"] =
      ordinaryQualifiers true ["acquire","gpu","shared","u32"] := rfl
  rcases operands with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩ <;>
    simp [decodeEntryOpcode,decodeEntryOrdinaryMemory,leftTokens,rightTokens,
    ordinaryVectorSuffix,qualifiers]

theorem state_first_release_store (env : OperandEnvironment)
    (operands : List PTX.Syntax.Operand) :
    decodeEntryOpcode env [] "st.shared.release.cta.u32" operands =
      decodeEntryOpcode env [] "st.release.cta.shared.u32" operands := by
  have leftTokens : opcodeTokens "st.shared.release.cta.u32" =
      ["st","shared","release","cta","u32"] := rfl
  have rightTokens : opcodeTokens "st.release.cta.shared.u32" =
      ["st","release","cta","shared","u32"] := rfl
  have qualifiers : ordinaryQualifiers false ["shared","release","cta","u32"] =
      ordinaryQualifiers false ["release","cta","shared","u32"] := rfl
  rcases operands with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩ <;>
    simp [decodeEntryOpcode,decodeEntryOrdinaryMemory,leftTokens,rightTokens,
    ordinaryVectorSuffix,qualifiers]

theorem state_first_volatile (env : OperandEnvironment)
    (operands : List PTX.Syntax.Operand) :
    decodeEntryOpcode env [] "ld.local.volatile.u32" operands =
      decodeEntryOpcode env [] "ld.volatile.local.u32" operands := by
  have leftTokens : opcodeTokens "ld.local.volatile.u32" =
      ["ld","local","volatile","u32"] := rfl
  have rightTokens : opcodeTokens "ld.volatile.local.u32" =
      ["ld","volatile","local","u32"] := rfl
  have qualifiers : ordinaryQualifiers true ["local","volatile","u32"] =
      ordinaryQualifiers true ["volatile","local","u32"] := rfl
  rcases operands with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩ <;>
    simp [decodeEntryOpcode,decodeEntryOrdinaryMemory,leftTokens,rightTokens,
    ordinaryVectorSuffix,qualifiers]

theorem state_first_vector_load (env : OperandEnvironment)
    (operands : List PTX.Syntax.Operand) :
    decodeEntryOpcode env [] "ld.global.relaxed.sys.v2.u32" operands =
      decodeEntryOpcode env [] "ld.relaxed.sys.global.v2.u32" operands := by
  have leftTokens : opcodeTokens "ld.global.relaxed.sys.v2.u32" =
      ["ld","global","relaxed","sys","v2","u32"] := rfl
  have rightTokens : opcodeTokens "ld.relaxed.sys.global.v2.u32" =
      ["ld","relaxed","sys","global","v2","u32"] := rfl
  have qualifiers : ordinaryQualifiers true ["global","relaxed","sys","u32"] =
      ordinaryQualifiers true ["relaxed","sys","global","u32"] := rfl
  rcases operands with _ | ⟨first, _ | ⟨second, _ | ⟨third, rest⟩⟩⟩ <;>
    simp [decodeEntryOpcode,decodeEntryOrdinaryMemory,leftTokens,rightTokens,
    ordinaryVectorSuffix,qualifiers]

def env : OperandEnvironment :=
  ⟨[⟨"%r".toList,4,32⟩,⟨"%rd".toList,2,64⟩],[]⟩
def address : PTX.Syntax.Operand := .address [.register "%rd0"]

theorem normative_load_retains_all_attributes :
    decodeEntryOpcode env [] "ld.global.relaxed.gpu.u32" [.register "%r0",address] =
      .ok (.load ⟨.unsigned .w32,.global,⟨.relaxed,some .gpu,.generic⟩,
        0,⟨.register 4,0⟩⟩) := rfl

theorem illegal_qualifiers_still_rejected :
    (decodeEntryOpcode env [] "ld.global.release.gpu.u32"
      [.register "%r0",address]).toOption=none ∧
    (decodeEntryOpcode env [] "st.shared.acquire.cta.u32"
      [address,.register "%r0"]).toOption=none ∧
    (decodeEntryOpcode env [] "ld.param.acquire.gpu.u32"
      [.register "%r0",address]).toOption=none ∧
    (decodeEntryOpcode env [] "ld.global.relaxed.warp.u32"
      [.register "%r0",address]).toOption=none ∧
    (decodeEntryOpcode env [] "ld.global.nc.u32"
      [.register "%r0",address]).toOption=none := ⟨rfl,rfl,rfl,rfl,rfl⟩

def sourceModule (version target opcode : String) (afterExit : Bool := false) : PTX.Syntax.Module :=
  ⟨"",[[".version",version],[".target",target],[".address_size","64"]],[],
    [⟨"memory_qualifiers",[".visible",".entry","memory_qualifiers","(",")"],
      [.declaration [".reg",".u32","%r","<","4",">"],
       .declaration [".reg",".u64","%rd","<","2",">"]] ++
      (if afterExit then [.instruction none "ret" []] else []) ++
      [.instruction none opcode [.register "%r0",address],
       .instruction none "ret" []]⟩]⟩

theorem checked_module_accepts_normative_spelling :
    (decodeSingleEntryModule
      (sourceModule "6.0" "sm_70" "ld.global.relaxed.gpu.u32") []).toOption.isSome=true := rfl

theorem checked_module_keeps_local_volatile_version_boundary :
    (decodeSingleEntryModule
      (sourceModule "9.0" "sm_90" "ld.local.volatile.u32") []).toOption.isNone=true ∧
    (decodeSingleEntryModule
      (sourceModule "9.1" "sm_90" "ld.local.volatile.u32") []).toOption.isSome=true ∧
    (decodeSingleEntryModule
      (sourceModule "9.0" "sm_90" "ld.local.volatile.u32" true) []).toOption.isNone=true :=
  ⟨rfl,rfl,rfl⟩

#print axioms state_first_relaxed_load
#print axioms state_first_acquire_load
#print axioms state_first_release_store
#print axioms state_first_volatile
#print axioms state_first_vector_load
#print axioms normative_load_retains_all_attributes
#print axioms illegal_qualifiers_still_rejected
#print axioms checked_module_accepts_normative_spelling
#print axioms checked_module_keeps_local_volatile_version_boundary
end PTX.Model.Tests.MemoryQualifierOrder
