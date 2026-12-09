import Common.Proof
namespace PTX.Tests.RealAdmission
open PTX.Model
theorem ordinary_real_gate_is_separate :
    foundationOrdinaryMemoryType (.float .f32)=true ∧
    foundationOrdinaryMemoryType (.float .f64)=true ∧
    foundationMemoryType (.float .f32)=false ∧
    foundationMemoryType (.float .f64)=false := by decide

theorem rounded_real_fma_profile (rounding : FloatRounding) :
    foundationRealFmaForm .f32 ⟨some rounding,.precise,false,false⟩=true ∧
    foundationRealFmaForm .f64 ⟨some rounding,.precise,false,false⟩=true := by
  cases rounding <;> decide

theorem unconnected_real_fma_forms_rejected :
    foundationRealFmaForm .f16 ⟨some .rn,.precise,false,false⟩=false ∧
    foundationRealFmaForm .f32 ⟨none,.precise,false,false⟩=false ∧
    foundationRealFmaForm .f32 ⟨some .rn,.precise,true,false⟩=false ∧
    foundationRealFmaForm .f32 ⟨some .rn,.precise,false,true⟩=false := by decide

theorem float_atomic_still_rejected (spec : ScalarAtomic) :
    foundationAtomicForm {spec with type:=.float .f32}=false ∧
    foundationAtomicForm {spec with type:=.float .f64}=false := by
  constructor <;> rfl

#print axioms ordinary_real_gate_is_separate
#print axioms rounded_real_fma_profile
#print axioms unconnected_real_fma_forms_rejected
#print axioms float_atomic_still_rejected

end PTX.Tests.RealAdmission
