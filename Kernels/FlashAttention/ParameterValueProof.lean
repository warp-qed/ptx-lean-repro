import Kernels.FlashAttention.MemoryGraphProof
import Kernels.FlashAttention.LaunchArgumentsProof
namespace FlashAttention
open PTX.Model
theorem unsigned64_shape (value : Scalar) (ht : (ScalarType.unsigned .w64).accepts value) :
    ∃ bits : BitVec 64,value=.bits 64 bits := by
  cases value with
  | predicate _=>cases ht
  | real _ _=>cases ht
  | packedReal _ _ _=>cases ht
  | bits width bits=>
    change width=64 at ht
    cases ht
    exact ⟨bits,rfl⟩
#print axioms unsigned64_shape

theorem unsigned32_shape (value : Scalar) (ht : (ScalarType.unsigned .w32).accepts value) :
    ∃ bits : BitVec 32,value=.bits 32 bits := by
  cases value with
  | predicate _=>cases ht
  | real _ _=>cases ht
  | packedReal _ _ _=>cases ht
  | bits width bits=>
    change width=32 at ht
    cases ht
    exact ⟨bits,rfl⟩
#print axioms unsigned32_shape

theorem real32_shape (value : Scalar) (ht : (ScalarType.float .f32).accepts value) :
    ∃ x : ℝ,value=.real .f32 x := by
  cases value with
  | predicate _ => cases ht
  | bits _ _ => cases ht
  | packedReal _ _ _ => cases ht
  | real format x =>
    change FloatFormat.f32=format at ht
    cases ht
    exact ⟨x,rfl⟩
#print axioms real32_shape

theorem consistent_parameter_registers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState (initial:=initial) p profile thread (e.execution.oracle thread) 8).registers (slotDst slot)=
      some (parameterExpectedValue p alpha slot) := by
  obtain ⟨answers,ho,hstates⟩:=complete_parameter_normal_form (initial:=initial) p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  have expectedSource:=pre_argument_source p initial q k v alpha pre slot
  have hvalue : (answers slot).value=parameterExpectedValue p alpha slot := by
    have same:=argument_source_value_unique p slot (answers slot)
      (parameterArguments p alpha slot).value (ho slot)
      ⟨(parameterArguments p alpha slot).encoded,expectedSource⟩
    have canonical : (parameterArguments p alpha slot).value=parameterExpectedValue p alpha slot := by
      fin_cases slot <;> rfl
    exact same.trans canonical
  rw [hstates 8 (by omega)]
  exact (parameter_prefix_register p thread answers slot).trans (congrArg some hvalue)

#print axioms consistent_parameter_registers
end FlashAttention
