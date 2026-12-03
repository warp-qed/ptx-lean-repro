import Kernels.AmpereTiledMatmul.WriteSpacesProof
namespace AmpereTiledMatmul
open PTX.Model

private theorem unsigned64_shape (value : Scalar)
    (typed : (ScalarType.unsigned .w64).accepts value) :
    ∃ bits : BitVec 64,value=.bits 64 bits := by
  cases value with
  | predicate _=>cases typed
  | real _ _=>cases typed
  | packedReal _ _ _=>cases typed
  | bits width bits=>
    change width=64 at typed
    cases typed
    exact ⟨bits,rfl⟩

private theorem unsigned32_shape (value : Scalar)
    (typed : (ScalarType.unsigned .w32).accepts value) :
    ∃ bits : BitVec 32,value=.bits 32 bits := by
  cases value with
  | predicate _=>cases typed
  | real _ _=>cases typed
  | packedReal _ _ _=>cases typed
  | bits width bits=>
    change width=32 at typed
    cases typed
    exact ⟨bits,rfl⟩

theorem pre_parameter_a (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,0+i.val⟩=integerBytes 8 p.a i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨0+i.val,by omega⟩
  have h8 : 0+i.val<8 := by omega
  simp only [parameterByte,h8,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_a_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 0=.scalar (.bits 64 p.a) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 0
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.a := by
    apply integerBytes_injective 8
    intro i
    have hb : integerBytes 8 bits i=initial ⟨3,0+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_a p initial a b pre i)
  simpa [valueEq] using ho

#print axioms pre_parameter_a
#print axioms parameter_a_of_enabled_witness

theorem pre_parameter_b (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,8+i.val⟩=integerBytes 8 p.b i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨8+i.val,by omega⟩
  have h8 : ¬8+i.val<8 := by omega
  have h16 : 8+i.val<16 := by omega
  simp only [parameterByte,h8,h16,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_b_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 1=.scalar (.bits 64 p.b) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 1
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.b := by
    apply integerBytes_injective 8
    intro i
    have hb : integerBytes 8 bits i=initial ⟨3,8+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_b p initial a b pre i)
  simpa [valueEq] using ho

#print axioms pre_parameter_b
#print axioms parameter_b_of_enabled_witness

theorem pre_parameter_c (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,16+i.val⟩=integerBytes 8 p.c i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨16+i.val,by omega⟩
  have h8 : ¬16+i.val<8 := by omega
  have h16 : ¬16+i.val<16 := by omega
  have h24 : 16+i.val<24 := by omega
  simp only [parameterByte,h8,h16,h24,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_c_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 2=.scalar (.bits 64 p.c) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 2
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.c := by
    apply integerBytes_injective 8
    intro i
    have hb : integerBytes 8 bits i=initial ⟨3,16+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_c p initial a b pre i)
  simpa [valueEq] using ho

#print axioms pre_parameter_c
#print axioms parameter_c_of_enabled_witness

theorem pre_parameter_m (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 4) :
    initial ⟨3,24+i.val⟩=integerBytes 4 p.m i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨24+i.val,by omega⟩
  have h8 : ¬24+i.val<8 := by omega
  have h16 : ¬24+i.val<16 := by omega
  have h24 : ¬24+i.val<24 := by omega
  have h28 : 24+i.val<28 := by omega
  simp only [parameterByte,h8,h16,h24,h28,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_m_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 3=.scalar (.bits 32 p.m) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 3
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.m := by
    apply integerBytes_injective 4
    intro i
    have hb : integerBytes 4 bits i=initial ⟨3,24+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_m p initial a b pre i)
  simpa [valueEq] using ho

#print axioms pre_parameter_m
#print axioms parameter_m_of_enabled_witness

theorem pre_parameter_n (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 4) :
    initial ⟨3,28+i.val⟩=integerBytes 4 p.n i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨28+i.val,by omega⟩
  have h8 : ¬28+i.val<8 := by omega
  have h16 : ¬28+i.val<16 := by omega
  have h24 : ¬28+i.val<24 := by omega
  have h28 : ¬28+i.val<28 := by omega
  have h32 : 28+i.val<32 := by omega
  simp only [parameterByte,h8,h16,h24,h28,h32,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_n_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 4=.scalar (.bits 32 p.n) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 4
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.n := by
    apply integerBytes_injective 4
    intro i
    have hb : integerBytes 4 bits i=initial ⟨3,28+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_n p initial a b pre i)
  simpa [valueEq] using ho

#print axioms pre_parameter_n
#print axioms parameter_n_of_enabled_witness

theorem pre_parameter_k (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat)
    (pre : Pre p initial a b) (i : Fin 4) :
    initial ⟨3,32+i.val⟩=integerBytes 4 p.k i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨32+i.val,by omega⟩
  have h8 : ¬32+i.val<8 := by omega
  have h16 : ¬32+i.val<16 := by omega
  have h24 : ¬32+i.val<24 := by omega
  have h28 : ¬32+i.val<28 := by omega
  have h32 : ¬32+i.val<32 := by omega
  simp only [parameterByte,h8,h16,h24,h28,h32,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem parameter_k_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 5=.scalar (.bits 32 p.k) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩:=
    parameter_bytes_of_enabled_witness p profile initial e admission complete w laws thread 5
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have valueEq : bits=p.k := by
    apply integerBytes_injective 4
    intro i
    have hb : integerBytes 4 bits i=initial ⟨3,32+i.val⟩ := by
      simpa [slotOffset] using hbytes i
    exact hb.trans (pre_parameter_k p initial a b pre i)
  simpa [valueEq] using ho

#print axioms pre_parameter_k
#print axioms parameter_k_of_enabled_witness


/-- Expected launch arguments, used only as the conclusion of recovery. -/
def expectedParameterValue (p : Params) (slot : ParameterSlot) : Scalar :=
  match slot.val with
  | 0=>.bits 64 p.a | 1=>.bits 64 p.b | 2=>.bits 64 p.c
  | 3=>.bits 32 p.m | 4=>.bits 32 p.n | _=>.bits 32 p.k

theorem parameter_oracle_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    e.execution.oracle thread slot.val=.scalar (expectedParameterValue p slot) := by
  fin_cases slot
  · exact parameter_a_of_enabled_witness p profile initial a b pre e admission complete w laws thread
  · exact parameter_b_of_enabled_witness p profile initial a b pre e admission complete w laws thread
  · exact parameter_c_of_enabled_witness p profile initial a b pre e admission complete w laws thread
  · exact parameter_m_of_enabled_witness p profile initial a b pre e admission complete w laws thread
  · exact parameter_n_of_enabled_witness p profile initial a b pre e admission complete w laws thread
  · exact parameter_k_of_enabled_witness p profile initial a b pre e admission complete w laws thread

/-- Connect bytewise recovery to the actual interpreter prefix used by the
existing coordinate and loop proofs. The explicit enabled-laws premise remains. -/
theorem parameter_registers_of_enabled_witness (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a : Matrix p.m.toNat p.k.toNat)
    (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState p profile thread (e.execution.oracle thread) 6).registers (slotDst slot)=
      some (expectedParameterValue p slot) := by
  obtain ⟨answers,ho,hprefix⟩:=complete_parameter_normal_form p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  rw [hprefix 6 (by decide),parameter_prefix_register]
  have known:=parameter_oracle_of_enabled_witness p profile initial a b pre e admission complete w laws thread slot
  have eq:= (ho slot).symm.trans known
  have valueEq : (answers slot).value=expectedParameterValue p slot := by
    injection eq
  rw [valueEq]

#print axioms parameter_oracle_of_enabled_witness
#print axioms parameter_registers_of_enabled_witness

end AmpereTiledMatmul
