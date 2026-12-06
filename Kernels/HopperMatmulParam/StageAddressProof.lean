import Kernels.HopperMatmulParam.StageControlProof
namespace HopperMatmulParam
open PTX.Model

def stageIndex (counter : BitVec 32) : Fin 2 :=
  ⟨counter.toNat%2,Nat.mod_lt _ (by decide)⟩

theorem stage_word_cases (counter : BitVec 32) :
    stageWord counter=0#32 ∨ stageWord counter=1#32 := by
  have bound : (stageWord counter).toNat<2 := by
    rw [stage_word_nat]
    exact Nat.mod_lt _ (by decide)
  have casesNat : (stageWord counter).toNat=0 ∨ (stageWord counter).toNat=1 := by omega
  rcases casesNat with h | h
  · left
    apply BitVec.eq_of_toNat_eq
    change (stageWord counter).toNat=0
    exact h
  · right
    apply BitVec.eq_of_toNat_eq
    change (stageWord counter).toNat=1
    exact h

theorem phase_word_nat (counter : BitVec 32) :
    (phaseWord counter).toNat=(counter.toNat/2)%2 := by
  simp [phaseWord,halfWord,integerShift,Nat.shiftRight_eq_div_pow]

theorem stage_pointers (counter : BitVec 32) :
    (aStageWord counter).setWidth 64=descriptorDecodeBytes (aBufferStart (stageIndex counter)) ∧
    (bStageWord counter).setWidth 64=descriptorDecodeBytes (bBufferStart (stageIndex counter)) ∧
    (barrierWord counter).setWidth 64=barrierPointer (stageIndex counter) := by
  rcases stage_word_cases counter with h | h
  · have index : stageIndex counter=(0:Fin 2) := by
      apply Fin.ext
      change counter.toNat%2=0
      rw [←stage_word_nat counter,h]
      rfl
    rw [index]
    unfold aStageWord bStageWord bStageLow barrierWord barrierLow
    rw [h]
    exact ⟨rfl,rfl,rfl⟩
  · have index : stageIndex counter=(1:Fin 2) := by
      apply Fin.ext
      change counter.toNat%2=1
      rw [←stage_word_nat counter,h]
      rfl
    rw [index]
    unfold aStageWord bStageWord bStageLow barrierWord barrierLow
    rw [h]
    exact ⟨rfl,rfl,rfl⟩

theorem stage_preserves_counter (counter : BitVec 32) (s : MachineState) :
    (stagePrefix counter s 8).registers 6=s.registers 6 := by
  simp [stagePrefix,stageDst,stageValue,MachineState.write,MachineState.advance,PTX.put]

theorem stage_preserves_accumulators (counter : BitVec 32) (s : MachineState)
    (element : Fin 4) :
    (stagePrefix counter s 8).registers (30+element.val)=s.registers (30+element.val) := by
  fin_cases element <;>
    simp [stagePrefix,stageDst,stageValue,MachineState.write,MachineState.advance,PTX.put]

theorem actual_wait_pointer (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (s : MachineState) :
    (stagePrefix counter s 8).memoryPointer (geometry p) thread ⟨.register 13,0⟩=
      .ok (barrierPointer (stageIndex counter)) := by
  have hb:=(stage_registers counter s).2.2.2.2
  simp [MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,hb,
    (stage_pointers counter).2.2,pure,Except.pure,bind,Except.bind]

#print axioms stage_word_cases
#print axioms phase_word_nat
#print axioms stage_pointers
#print axioms stage_preserves_counter
#print axioms stage_preserves_accumulators
#print axioms actual_wait_pointer
end HopperMatmulParam
