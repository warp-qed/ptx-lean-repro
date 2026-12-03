import Kernels.MoEExperts.ParameterByteProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def expectedAnswer (p : Params) (slot : ParameterSlot) : ParameterAnswer slot :=
  match slot with
  | ⟨0,_⟩=>⟨.bits 64 (p.arena.pointer 2),⟨8,by decide,integerBytes 8 (p.arena.pointer 2)⟩,rfl,rfl,rfl⟩
  | ⟨1,_⟩=>⟨.bits 64 (p.arena.pointer 3),⟨8,by decide,integerBytes 8 (p.arena.pointer 3)⟩,rfl,rfl,rfl⟩
  | ⟨2,_⟩=>⟨.bits 64 (p.arena.pointer 4),⟨8,by decide,integerBytes 8 (p.arena.pointer 4)⟩,rfl,rfl,rfl⟩
  | ⟨3,_⟩=>⟨.bits 64 (p.arena.pointer 5),⟨8,by decide,integerBytes 8 (p.arena.pointer 5)⟩,rfl,rfl,rfl⟩
  | ⟨4,_⟩=>⟨.bits 64 (p.arena.pointer 6),⟨8,by decide,integerBytes 8 (p.arena.pointer 6)⟩,rfl,rfl,rfl⟩
  | ⟨5,_⟩=>⟨.bits 64 (p.arena.pointer 7),⟨8,by decide,integerBytes 8 (p.arena.pointer 7)⟩,rfl,rfl,rfl⟩
  | ⟨6,_⟩=>⟨.bits 32 (p.arena.n),⟨4,by decide,integerBytes 4 (p.arena.n)⟩,rfl,rfl,rfl⟩
  | ⟨7,_⟩=>⟨.bits 32 (p.arena.d),⟨4,by decide,integerBytes 4 (p.arena.d)⟩,rfl,rfl,rfl⟩
  | ⟨8,_⟩=>⟨.bits 32 (p.arena.h),⟨4,by decide,integerBytes 4 (p.arena.h)⟩,rfl,rfl,rfl⟩
  | ⟨n+9,bound⟩=>False.elim (by omega)

theorem pre_parameter_bytes (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (slot : ParameterSlot) (i : Fin (expectedAnswer p slot).encoded.size) :
    initial ⟨3,slotOffset slot+i.val⟩=(expectedAnswer p slot).encoded.bytes i := by
  fin_cases slot
  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨0+i.val,by omega⟩
    have before : 0+i.val<48 := by omega
    have divide : (0+i.val)/8=0 := by omega
    have modulo : (0+i.val)%8=i.val := by omega
    simp only [Nat.zero_add] at before divide modulo
    have result : initial ⟨3,0+i.val⟩=integerBytes 8 (p.arena.pointer 2) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,expectedAnswer,slotOffset] using h
    change initial ⟨3,0+i.val⟩=integerBytes 8 (p.arena.pointer 2) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 2)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨8+i.val,by omega⟩
    have before : 8+i.val<48 := by omega
    have divide : (8+i.val)/8=1 := by omega
    have modulo : (8+i.val)%8=i.val := by omega
    have result : initial ⟨3,8+i.val⟩=integerBytes 8 (p.arena.pointer 3) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,expectedAnswer,slotOffset] using h
    change initial ⟨3,8+i.val⟩=integerBytes 8 (p.arena.pointer 3) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 3)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨16+i.val,by omega⟩
    have before : 16+i.val<48 := by omega
    have divide : (16+i.val)/8=2 := by omega
    have modulo : (16+i.val)%8=i.val := by omega
    have result : initial ⟨3,16+i.val⟩=integerBytes 8 (p.arena.pointer 4) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,expectedAnswer,slotOffset] using h
    change initial ⟨3,16+i.val⟩=integerBytes 8 (p.arena.pointer 4) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 4)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨24+i.val,by omega⟩
    have before : 24+i.val<48 := by omega
    have divide : (24+i.val)/8=3 := by omega
    have modulo : (24+i.val)%8=i.val := by omega
    have result : initial ⟨3,24+i.val⟩=integerBytes 8 (p.arena.pointer 5) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,expectedAnswer,slotOffset] using h
    change initial ⟨3,24+i.val⟩=integerBytes 8 (p.arena.pointer 5) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 5)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨32+i.val,by omega⟩
    have before : 32+i.val<48 := by omega
    have divide : (32+i.val)/8=4 := by omega
    have modulo : (32+i.val)%8=i.val := by omega
    have result : initial ⟨3,32+i.val⟩=integerBytes 8 (p.arena.pointer 6) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,expectedAnswer,slotOffset] using h
    change initial ⟨3,32+i.val⟩=integerBytes 8 (p.arena.pointer 6) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 6)) (Fin.ext rfl))

  · have hi : i.val<8:=i.isLt
    have h:=pre.parameters ⟨40+i.val,by omega⟩
    have before : 40+i.val<48 := by omega
    have divide : (40+i.val)/8=5 := by omega
    have modulo : (40+i.val)%8=i.val := by omega
    have result : initial ⟨3,40+i.val⟩=integerBytes 8 (p.arena.pointer 7) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,divide,modulo,parameterPointer,expectedAnswer,slotOffset] using h
    change initial ⟨3,40+i.val⟩=integerBytes 8 (p.arena.pointer 7) i
    exact result.trans (congrArg (integerBytes 8 (p.arena.pointer 7)) (Fin.ext rfl))

  · have hi : i.val<4:=i.isLt
    have h:=pre.parameters ⟨48+i.val,by omega⟩
    have before : ¬(48+i.val<48) := by omega
    have afterN : (48+i.val<52) := by omega
    have afterD : (48+i.val<56) := by omega
    have result : initial ⟨3,48+i.val⟩=integerBytes 4 (p.arena.n) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,afterN,afterD,expectedAnswer,slotOffset] using h
    change initial ⟨3,48+i.val⟩=integerBytes 4 (p.arena.n) i
    exact result.trans (congrArg (integerBytes 4 (p.arena.n)) (Fin.ext rfl))

  · have hi : i.val<4:=i.isLt
    have h:=pre.parameters ⟨52+i.val,by omega⟩
    have before : ¬(52+i.val<48) := by omega
    have afterN : ¬(52+i.val<52) := by omega
    have afterD : (52+i.val<56) := by omega
    have result : initial ⟨3,52+i.val⟩=integerBytes 4 (p.arena.d) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,afterN,afterD,expectedAnswer,slotOffset] using h
    change initial ⟨3,52+i.val⟩=integerBytes 4 (p.arena.d) i
    exact result.trans (congrArg (integerBytes 4 (p.arena.d)) (Fin.ext rfl))

  · have hi : i.val<4:=i.isLt
    have h:=pre.parameters ⟨56+i.val,by omega⟩
    have before : ¬(56+i.val<48) := by omega
    have afterN : ¬(56+i.val<52) := by omega
    have afterD : ¬(56+i.val<56) := by omega
    have result : initial ⟨3,56+i.val⟩=integerBytes 4 (p.arena.h) ⟨i.val,hi⟩ := by
      simpa [parameterByte,before,afterN,afterD,expectedAnswer,slotOffset] using h
    change initial ⟨3,56+i.val⟩=integerBytes 4 (p.arena.h) i
    exact result.trans (congrArg (integerBytes 4 (p.arena.h)) (Fin.ext rfl))

theorem consistent_parameters (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    e.execution.oracle thread slot.val=.scalar (expectedAnswer p slot).value := by
  fin_cases slot
  · obtain ⟨value,encoded,size,oracle,typed,encoding,bytes⟩ :=
      consistent_parameter_bytes p profile initial e consistent complete thread 0
    obtain ⟨bits,rfl⟩:=unsigned64_shape value typed
    change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at encoding
    cases encoding
    have equal : bits=p.arena.pointer 2 := by
      apply integerBytes_injective 8
      intro i
      exact (bytes i).trans (pre_parameter_bytes p initial routes inputs weights pre 0 i)
    simpa [expectedAnswer,equal] using oracle
  · obtain ⟨value,encoded,size,oracle,typed,encoding,bytes⟩ :=
      consistent_parameter_bytes p profile initial e consistent complete thread 1
    obtain ⟨bits,rfl⟩:=unsigned64_shape value typed
    change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at encoding
    cases encoding
    have equal : bits=p.arena.pointer 3 := by
      apply integerBytes_injective 8
      intro i
      exact (bytes i).trans (pre_parameter_bytes p initial routes inputs weights pre 1 i)
    simpa [expectedAnswer,equal] using oracle
  · obtain ⟨value,encoded,size,oracle,typed,encoding,bytes⟩ :=
      consistent_parameter_bytes p profile initial e consistent complete thread 2
    obtain ⟨bits,rfl⟩:=unsigned64_shape value typed
    change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at encoding
    cases encoding
    have equal : bits=p.arena.pointer 4 := by
      apply integerBytes_injective 8
      intro i
      exact (bytes i).trans (pre_parameter_bytes p initial routes inputs weights pre 2 i)
    simpa [expectedAnswer,equal] using oracle
  · obtain ⟨value,encoded,size,oracle,typed,encoding,bytes⟩ :=
      consistent_parameter_bytes p profile initial e consistent complete thread 3
    obtain ⟨bits,rfl⟩:=unsigned64_shape value typed
    change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at encoding
    cases encoding
    have equal : bits=p.arena.pointer 5 := by
      apply integerBytes_injective 8
      intro i
      exact (bytes i).trans (pre_parameter_bytes p initial routes inputs weights pre 3 i)
    simpa [expectedAnswer,equal] using oracle
  · obtain ⟨value,encoded,size,oracle,typed,encoding,bytes⟩ :=
      consistent_parameter_bytes p profile initial e consistent complete thread 4
    obtain ⟨bits,rfl⟩:=unsigned64_shape value typed
    change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at encoding
    cases encoding
    have equal : bits=p.arena.pointer 6 := by
      apply integerBytes_injective 8
      intro i
      exact (bytes i).trans (pre_parameter_bytes p initial routes inputs weights pre 4 i)
    simpa [expectedAnswer,equal] using oracle
  · obtain ⟨value,encoded,size,oracle,typed,encoding,bytes⟩ :=
      consistent_parameter_bytes p profile initial e consistent complete thread 5
    obtain ⟨bits,rfl⟩:=unsigned64_shape value typed
    change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at encoding
    cases encoding
    have equal : bits=p.arena.pointer 7 := by
      apply integerBytes_injective 8
      intro i
      exact (bytes i).trans (pre_parameter_bytes p initial routes inputs weights pre 5 i)
    simpa [expectedAnswer,equal] using oracle
  · obtain ⟨value,encoded,size,oracle,typed,encoding,bytes⟩ :=
      consistent_parameter_bytes p profile initial e consistent complete thread 6
    obtain ⟨bits,rfl⟩:=unsigned32_shape value typed
    change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at encoding
    cases encoding
    have equal : bits=p.arena.n := by
      apply integerBytes_injective 4
      intro i
      exact (bytes i).trans (pre_parameter_bytes p initial routes inputs weights pre 6 i)
    simpa [expectedAnswer,equal] using oracle
  · obtain ⟨value,encoded,size,oracle,typed,encoding,bytes⟩ :=
      consistent_parameter_bytes p profile initial e consistent complete thread 7
    obtain ⟨bits,rfl⟩:=unsigned32_shape value typed
    change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at encoding
    cases encoding
    have equal : bits=p.arena.d := by
      apply integerBytes_injective 4
      intro i
      exact (bytes i).trans (pre_parameter_bytes p initial routes inputs weights pre 7 i)
    simpa [expectedAnswer,equal] using oracle
  · obtain ⟨value,encoded,size,oracle,typed,encoding,bytes⟩ :=
      consistent_parameter_bytes p profile initial e consistent complete thread 8
    obtain ⟨bits,rfl⟩:=unsigned32_shape value typed
    change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at encoding
    cases encoding
    have equal : bits=p.arena.h := by
      apply integerBytes_injective 4
      intro i
      exact (bytes i).trans (pre_parameter_bytes p initial routes inputs weights pre 8 i)
    simpa [expectedAnswer,equal] using oracle

theorem consistent_parameter_registers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState p profile thread (e.execution.oracle thread) 9).registers (slotDst slot)=
      some (expectedAnswer p slot).value := by
  obtain ⟨answers,oracle,states⟩:=complete_parameter_normal_form p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  rw [states 9 (by omega)]
  have value : (answers slot).value=(expectedAnswer p slot).value :=
    OracleValue.scalar.inj ((oracle slot).symm.trans
      (consistent_parameters p profile initial routes inputs weights pre e consistent complete thread slot))
  exact (parameter_prefix_register p thread answers slot).trans (congrArg some value)

#print axioms pre_parameter_bytes
#print axioms consistent_parameters
#print axioms consistent_parameter_registers
end MoEExperts
