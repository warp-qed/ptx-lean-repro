import Common.Proof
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

def ldValid : LdMatrixInstruction :=
  ⟨.four,false,.f16,.sharedCTA,⟨.register 0,0⟩,(fun i=>1+i.val),false⟩
theorem ld_supported_form_admitted : foundationLdMatrixForm ldValid=true := rfl
theorem ld_wrong_format_rejected :
    foundationLdMatrixForm {ldValid with format:=.f32}=false := rfl
theorem ld_global_space_rejected :
    foundationLdMatrixForm {ldValid with space:=.global}=false := rfl
theorem ld_duplicate_destination_rejected :
    foundationLdMatrixForm {ldValid with destination:=fun _=>1}=false := rfl

end Tests.MatrixAdmission

end PTX.Model
