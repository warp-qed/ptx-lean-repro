import Common.Proof
namespace PTX.Model.Tests.RealArithmeticAdmission
def modeFor (op : RealBinary) : FloatMode :=
  ⟨if op==.div then some .rn else none,.precise,false,false⟩
theorem supported_binary_family (op : RealBinary) :
    foundationOpcodeReason 1 (.scalar (.realBinary op .f32 (modeFor op)
      0 (.register 1) (.register 2)))=none := by
  cases op <;> rfl
theorem plain_double_max_admitted :
    foundationOpcodeReason 1 (.scalar (.realBinary .max .f64 ⟨none,.precise,false,false⟩
      0 (.register 1) (.register 2)))=none := rfl
theorem exp2_approx_admitted :
    foundationOpcodeReason 1 (.scalar (.realUnary .exp2 .f32 ⟨none,.approx,false,false⟩
      0 (.register 1)))=none := rfl
theorem exp2_double_rejected :
    foundationOpcodeReason 1 (.scalar (.realUnary .exp2 .f64 ⟨none,.approx,false,false⟩
      0 (.register 1)))≠none := by decide
theorem saturated_binary_rejected :
    foundationOpcodeReason 1 (.scalar (.realBinary .add .f32 ⟨none,.precise,false,true⟩
      0 (.register 1) (.register 2)))≠none := by decide
#print axioms supported_binary_family
#print axioms plain_double_max_admitted
#print axioms exp2_approx_admitted
#print axioms exp2_double_rejected
#print axioms saturated_binary_rejected
end PTX.Model.Tests.RealArithmeticAdmission
