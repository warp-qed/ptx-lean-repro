import Common.PTX
namespace PTX.Model
namespace Tests.MatrixAdmission
def validSpec : Mma16816Instruction :=
  ⟨.f16,fun i=>i.val,fun i=>.register (4+i.val),
    fun i=>.register (8+i.val),fun i=>.register (10+i.val)⟩

theorem mma_supported_form_admitted : foundationMmaForm validSpec=true := rfl
theorem mma_duplicate_result_rejected :
    foundationMmaForm {validSpec with destination:=fun _=>0}=false := rfl
theorem mma_wrong_format_rejected :
    foundationMmaForm {validSpec with format:=.f32}=false := rfl
theorem mma_literal_input_rejected :
    foundationMmaForm {validSpec with a:=fun _=>.immediate (.bits 32 0)}=false := rfl

end Tests.MatrixAdmission

end PTX.Model
