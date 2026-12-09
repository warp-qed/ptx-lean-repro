import Common.Proof

namespace PTX.Model.Tests.Admission
def move : Instruction := ⟨none,.scalar (.move (.unsigned .w32) 0 (.special .tidX))⟩
def exitInstruction : Instruction := ⟨none,.scalar .exit⟩
def loadParameter : Instruction :=
  ⟨none,.load ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,1,⟨.immediate (.bits 64 0),0⟩⟩⟩
def atomicAdd : ScalarAtomic :=
  ⟨.unsigned .w32,.global,⟨.relaxed,some .gpu,.generic⟩,false,some 0,
    ⟨.register 1,0⟩,.immediate (.bits 32 1),none,.add⟩

theorem ordinary_program_admitted :
    checkFoundationProgram [loadParameter,move,⟨none,.atomic atomicAdd⟩,exitInstruction]=.ok () := by decide

theorem out_of_bounds_branch_rejected :
    checkFoundationProgram [⟨none,.scalar (.branch 1)⟩]=
      .error ⟨0,"branch target lies outside the program"⟩ := rfl

theorem in_bounds_branch_admitted :
    checkFoundationProgram [⟨none,.scalar (.branch 1)⟩,exitInstruction]=.ok () := rfl

theorem unreachable_unsupported_instruction_rejected :
    checkFoundationProgram [exitInstruction,⟨none,.load
      ⟨.pred,.global,⟨.weak,none,.generic⟩,0,⟨.register 1,0⟩⟩⟩]=
      .error ⟨1,"ordinary load form is outside foundational admission"⟩ := rfl

theorem wide_product_rejected :
    foundationScalarReason 1 (.product .wide false .w64 0 (.register 1) (.register 2))≠none := by decide

theorem store_immediate_rejected :
    foundationOpcodeReason 1 (.store ⟨.unsigned .w32,.global,⟨.weak,none,.generic⟩,
      .immediate (.bits 32 1),⟨.register 1,0⟩⟩)≠none := by decide

theorem parameter_store_rejected :
    foundationOpcodeReason 1 (.store ⟨.unsigned .w64,.param,⟨.weak,none,.generic⟩,
      .register 0,⟨.register 1,0⟩⟩)≠none := by decide

theorem invalid_atomic_scope_rejected :
    foundationOpcodeReason 1 (.atomic {atomicAdd with attributes := ⟨.relaxed,none,.generic⟩})≠none := by decide

theorem integer_supported_widths :
    foundationIntegerWidth .w16=true ∧ foundationIntegerWidth .w32=true ∧
      foundationIntegerWidth .w64=true ∧ foundationIntegerWidth .w128=false := by decide

end PTX.Model.Tests.Admission
