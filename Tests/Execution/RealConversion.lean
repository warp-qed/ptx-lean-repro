import Common.PTX.Execution.Unified
import Common.PTX.Syntax.Admission
import Common.Proof.Values.RealConversionRules

namespace PTX.Model.Tests.RealConversion
theorem admitted_half_to_single_conversion_preserves_exact_real (s : MachineState)
    (g : LaunchGeometry) (t : ThreadCoord g) (profile : MachineProfile)
    (env : MemoryEnvironment) (oracle : Oracle) (dst src : Register) (value : ℝ)
    (actual : s.registers src=some (.real .f16 value)) :
    s.evalOpcode g t profile env oracle
      (.realConversion ⟨.f16,.f32,none,dst,.register src⟩)=
        .ok (s.advance.write dst (.real .f32 value)) := by
  simp [MachineState.evalOpcode,MachineState.evalRealConversion,realConversionForm,
    MachineState.operand,actual,MachineState.real,FloatFormat.bytes,pure,Except.pure,bind,Except.bind]

theorem narrowing_requires_real_rounding_qualifier :
    (foundationOpcodeReason 1
      (.realConversion ⟨.f64,.f32,none,0,.register 1⟩)).isSome=true ∧
    foundationOpcodeReason 1
      (.realConversion ⟨.f64,.f32,some .rn,0,.register 1⟩)=none := by
  constructor <;> rfl

theorem widening_does_not_accept_an_illegal_float_rounding_qualifier :
    (foundationOpcodeReason 1
      (.realConversion ⟨.f32,.f64,some .rn,0,.register 1⟩)).isSome=true := rfl

theorem real_conversion_queries_no_Oracle (s : MachineState)
    (g : LaunchGeometry) (t : ThreadCoord g) (profile : MachineProfile)
    (env : MemoryEnvironment) (first second : Oracle) (spec : RealConversionInstruction) :
    s.evalOpcode g t profile env first (.realConversion spec)=
      s.evalOpcode g t profile env second (.realConversion spec) := rfl

#print axioms admitted_half_to_single_conversion_preserves_exact_real
#print axioms narrowing_requires_real_rounding_qualifier
#print axioms widening_does_not_accept_an_illegal_float_rounding_qualifier
#print axioms real_conversion_queries_no_Oracle
end PTX.Model.Tests.RealConversion
