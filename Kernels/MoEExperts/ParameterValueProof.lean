import Kernels.MoEExperts.ParameterGraphProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem pre_parameter_bytes (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (slot : ParameterSlot) (i : Fin (parameterArguments p slot).encoded.size) :
    initial ⟨3,slotOffset slot+i.val⟩=(parameterArguments p slot).encoded.bytes i := by
  fin_cases slot
  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨0+i.val,by omega⟩
    have before : 0+i.val<48 := by omega
    have divide : (0+i.val)/8=0 := by omega
    have modulo : (0+i.val)%8=i.val := by omega
    simp only [Nat.zero_add] at before divide modulo
    have result : initial ⟨3,0+i.val⟩=integerBytes 8 (p.arena.pointer 2) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,parameterArguments,slotOffset] using h
    change initial ⟨3,0+i.val⟩=integerBytes 8 (p.arena.pointer 2) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 2)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨8+i.val,by omega⟩
    have before : 8+i.val<48 := by omega
    have divide : (8+i.val)/8=1 := by omega
    have modulo : (8+i.val)%8=i.val := by omega
    have result : initial ⟨3,8+i.val⟩=integerBytes 8 (p.arena.pointer 3) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,parameterArguments,slotOffset] using h
    change initial ⟨3,8+i.val⟩=integerBytes 8 (p.arena.pointer 3) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 3)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨16+i.val,by omega⟩
    have before : 16+i.val<48 := by omega
    have divide : (16+i.val)/8=2 := by omega
    have modulo : (16+i.val)%8=i.val := by omega
    have result : initial ⟨3,16+i.val⟩=integerBytes 8 (p.arena.pointer 4) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,parameterArguments,slotOffset] using h
    change initial ⟨3,16+i.val⟩=integerBytes 8 (p.arena.pointer 4) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 4)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨24+i.val,by omega⟩
    have before : 24+i.val<48 := by omega
    have divide : (24+i.val)/8=3 := by omega
    have modulo : (24+i.val)%8=i.val := by omega
    have result : initial ⟨3,24+i.val⟩=integerBytes 8 (p.arena.pointer 5) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,parameterArguments,slotOffset] using h
    change initial ⟨3,24+i.val⟩=integerBytes 8 (p.arena.pointer 5) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 5)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨32+i.val,by omega⟩
    have before : 32+i.val<48 := by omega
    have divide : (32+i.val)/8=4 := by omega
    have modulo : (32+i.val)%8=i.val := by omega
    have result : initial ⟨3,32+i.val⟩=integerBytes 8 (p.arena.pointer 6) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,parameterArguments,slotOffset] using h
    change initial ⟨3,32+i.val⟩=integerBytes 8 (p.arena.pointer 6) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 6)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨40+i.val,by omega⟩
    have before : 40+i.val<48 := by omega
    have divide : (40+i.val)/8=5 := by omega
    have modulo : (40+i.val)%8=i.val := by omega
    have result : initial ⟨3,40+i.val⟩=integerBytes 8 (p.arena.pointer 7) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,parameterArguments,slotOffset] using h
    change initial ⟨3,40+i.val⟩=integerBytes 8 (p.arena.pointer 7) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 7)) (Fin.ext rfl))

  · have hi : i.val<4:=i.isLt
    have h:=pre.parameters ⟨48+i.val,by omega⟩
    have before : ¬(48+i.val<48) := by omega
    have afterN : (48+i.val<52) := by omega
    have afterD : (48+i.val<56) := by omega
    have result : initial ⟨3,48+i.val⟩=integerBytes 4 (p.arena.n) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,afterN,afterD,parameterArguments,slotOffset] using h
    change initial ⟨3,48+i.val⟩=integerBytes 4 (p.arena.n) i
    exact result.trans (congrArg (integerBytes 4 (p.arena.n)) (Fin.ext rfl))

  · have hi : i.val<4:=i.isLt
    have h:=pre.parameters ⟨52+i.val,by omega⟩
    have before : ¬(52+i.val<48) := by omega
    have afterN : ¬(52+i.val<52) := by omega
    have afterD : (52+i.val<56) := by omega
    have result : initial ⟨3,52+i.val⟩=integerBytes 4 (p.arena.d) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,afterN,afterD,parameterArguments,slotOffset] using h
    change initial ⟨3,52+i.val⟩=integerBytes 4 (p.arena.d) i
    exact result.trans (congrArg (integerBytes 4 (p.arena.d)) (Fin.ext rfl))

  · have hi : i.val<4:=i.isLt
    have h:=pre.parameters ⟨56+i.val,by omega⟩
    have before : ¬(56+i.val<48) := by omega
    have afterN : ¬(56+i.val<52) := by omega
    have afterD : ¬(56+i.val<56) := by omega
    have result : initial ⟨3,56+i.val⟩=integerBytes 4 (p.arena.h) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,afterN,afterD,parameterArguments,slotOffset] using h
    change initial ⟨3,56+i.val⟩=integerBytes 4 (p.arena.h) i
    exact result.trans (congrArg (integerBytes 4 (p.arena.h)) (Fin.ext rfl))

theorem consistent_parameter_registers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState p profile thread (e.execution.oracle thread) 9).registers (slotDst slot)=
      some (parameterArguments p slot).value := by
  exact actual_parameter_register p profile thread (e.execution.oracle thread) slot

#print axioms pre_parameter_bytes
#print axioms consistent_parameter_registers
end MoEExperts
