import Frontend.Entry
import Common.Proof
namespace PTX.Model.Tests.RealArithmeticSource
open Source
def env : OperandEnvironment :=
  ⟨[⟨"%f".toList,3,32⟩,⟨"%r".toList,3,32⟩,⟨"%rd".toList,2,64⟩],[]⟩
theorem max_source :
    decodeEntryOpcode env [] "max.f32" [.register "%f0",.register "%f1",.register "%f2"]=
      .ok (.scalar (.realBinary .max .f32 ⟨none,.precise,false,false⟩ 0 (.register 1) (.register 2))) := rfl
theorem rounded_divide_source :
    decodeEntryOpcode env [] "div.rn.f32" [.register "%f0",.register "%f1",.register "%f2"]=
      .ok (.scalar (.realBinary .div .f32 ⟨some .rn,.precise,false,false⟩ 0 (.register 1) (.register 2))) := rfl
theorem exp2_source :
    decodeEntryOpcode env [] "ex2.approx.f32" [.register "%f0",.register "%f1"]=
      .ok (.scalar (.realUnary .exp2 .f32 ⟨none,.approx,false,false⟩ 0 (.register 1))) := rfl
theorem integer_wide_multiply_preserved :
    decodeEntryOpcode env [] "mul.wide.u32" [.register "%rd0",.register "%r0",.register "%r1"]=
      .ok (.scalar (.product .wide false .w32 6 (.register 3) (.register 4))) := rfl
theorem integer_low_multiply_preserved :
    decodeEntryOpcode env [] "mul.lo.u32" [.register "%r0",.register "%r1",.register "%r2"]=
      .ok (.scalar (.product .low false .w32 3 (.register 4) (.register 5))) := rfl
theorem rounded_max_rejected :
    (decodeEntryOpcode env [] "max.rn.f32" [.register "%f0",.register "%f1",.register "%f2"]).toOption=none := rfl
theorem exp2_ftz_rejected :
    (decodeEntryOpcode env [] "ex2.approx.ftz.f32" [.register "%f0",.register "%f1"]).toOption=none := rfl
theorem unqualified_divide_rejected :
    (decodeEntryOpcode env [] "div.f32" [.register "%f0",.register "%f1",.register "%f2"]).toOption=none := rfl
#print axioms max_source
#print axioms rounded_divide_source
#print axioms exp2_source
#print axioms integer_wide_multiply_preserved
#print axioms integer_low_multiply_preserved
#print axioms rounded_max_rejected
#print axioms exp2_ftz_rejected
#print axioms unqualified_divide_rejected
end PTX.Model.Tests.RealArithmeticSource
