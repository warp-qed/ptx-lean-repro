import Kernels.MoECombine.ParameterGraphProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem pre_parameter_bytes (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second)
    (slot : ParameterSlot) (i : Fin (parameterArguments p slot).encoded.size) :
    initial ⟨3,slotOffset slot+i.val⟩=(parameterArguments p slot).encoded.bytes i := by
  fin_cases slot
  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨0+i.val,by omega⟩
    have before : 0+i.val<24 := by omega
    have divide : (0+i.val)/8=0 := by omega
    have modulo : (0+i.val)%8=i.val := by omega
    simp only [Nat.zero_add] at before divide modulo
    have result : initial ⟨3,0+i.val⟩=integerBytes 8 (p.arena.pointer 6) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,parameterArguments,slotOffset] using h
    change initial ⟨3,0+i.val⟩=integerBytes 8 (p.arena.pointer 6) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 6)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨8+i.val,by omega⟩
    have before : 8+i.val<24 := by omega
    have divide : (8+i.val)/8=1 := by omega
    have modulo : (8+i.val)%8=i.val := by omega
    have result : initial ⟨3,8+i.val⟩=integerBytes 8 (p.arena.pointer 7) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,parameterArguments,slotOffset] using h
    change initial ⟨3,8+i.val⟩=integerBytes 8 (p.arena.pointer 7) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 7)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨16+i.val,by omega⟩
    have before : 16+i.val<24 := by omega
    have divide : (16+i.val)/8=2 := by omega
    have modulo : (16+i.val)%8=i.val := by omega
    have result : initial ⟨3,16+i.val⟩=integerBytes 8 (p.arena.pointer 8) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,parameterArguments,slotOffset] using h
    change initial ⟨3,16+i.val⟩=integerBytes 8 (p.arena.pointer 8) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 8)) (Fin.ext rfl))

  · have hi : i.val<4:=i.isLt
    have h:=pre.parameters ⟨24+i.val,by omega⟩
    have before : ¬(24+i.val<24) := by omega
    have afterN : (24+i.val<28) := by omega
    have result : initial ⟨3,24+i.val⟩=integerBytes 4 (p.arena.n) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,afterN,parameterArguments,slotOffset] using h
    change initial ⟨3,24+i.val⟩=integerBytes 4 (p.arena.n) i
    exact result.trans (congrArg (integerBytes 4 (p.arena.n)) (Fin.ext rfl))

  · have hi : i.val<4:=i.isLt
    have h:=pre.parameters ⟨28+i.val,by omega⟩
    have before : ¬(28+i.val<24) := by omega
    have afterN : ¬(28+i.val<28) := by omega
    have result : initial ⟨3,28+i.val⟩=integerBytes 4 (p.arena.h) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,afterN,parameterArguments,slotOffset] using h
    change initial ⟨3,28+i.val⟩=integerBytes 4 (p.arena.h) i
    exact result.trans (congrArg (integerBytes 4 (p.arena.h)) (Fin.ext rfl))

theorem consistent_parameter_registers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState p profile thread (e.execution.oracle thread) 5).registers (slotDst slot)=
      some (parameterArguments p slot).value := by
  exact actual_parameter_register p profile thread (e.execution.oracle thread) slot

#print axioms pre_parameter_bytes
#print axioms consistent_parameter_registers
end MoECombine
