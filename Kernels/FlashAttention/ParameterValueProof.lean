import Kernels.FlashAttention.MemoryGraphProof
namespace FlashAttention
open PTX.Model

theorem consistent_parameter_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    ∃ (value : Scalar) (encoded : EncodedScalar) (hsize : encoded.size=slotSize slot),
      e.execution.oracle thread slot.val=.scalar value ∧
      (slotType slot).accepts value ∧ encodeMemoryValue (slotType slot) value=some encoded ∧
      ∀ i : Fin encoded.size,encoded.bytes i=initial ⟨4,slotOffset slot+i.val⟩ := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  obtain ⟨value,encoded,hsize,id,ho,ht,he,hid,hreads⟩ :=
    complete_parameter_read_in_graph p profile initial e consistent.1 complete w.rf w.co w.sc thread slot
  refine ⟨value,encoded,hsize,ho,ht,he,?_⟩
  intro i
  have huntainted:=parameter_untainted p profile initial e w.rf w.co w.sc
    (w.cause e) (slotOffset slot+i.val) id
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨4,slotOffset slot+i.val⟩ (encoded.bytes i) (hreads i) huntainted
    (fun write written=>parameter_unwritten p profile initial e w.rf w.co w.sc
      (slotOffset slot+i.val) write written)
#print axioms consistent_parameter_bytes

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

theorem pre_parameter_q (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 8) :
    initial ⟨4,0+i.val⟩=integerBytes 8 p.q i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨0+i.val,by omega⟩
  have hb8 : 0+i.val<8 := by omega
  simpa [parameterByte,hb8] using h
#print axioms pre_parameter_q

theorem consistent_parameter_q (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 0=.scalar (.bits 64 p.q) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 0
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.q := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨4,0+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_q p initial q k v alpha pre i)
  simpa [hvalue] using ho
#print axioms consistent_parameter_q

theorem pre_parameter_k (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 8) :
    initial ⟨4,8+i.val⟩=integerBytes 8 p.k i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨8+i.val,by omega⟩
  have hb8 : ¬8+i.val<8 := by omega
  have hb16 : 8+i.val<16 := by omega
  simpa [parameterByte,hb8,hb16] using h
#print axioms pre_parameter_k

theorem consistent_parameter_k (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 1=.scalar (.bits 64 p.k) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 1
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.k := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨4,8+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_k p initial q k v alpha pre i)
  simpa [hvalue] using ho
#print axioms consistent_parameter_k

theorem pre_parameter_v (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 8) :
    initial ⟨4,16+i.val⟩=integerBytes 8 p.v i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨16+i.val,by omega⟩
  have hb8 : ¬16+i.val<8 := by omega
  have hb16 : ¬16+i.val<16 := by omega
  have hb24 : 16+i.val<24 := by omega
  simpa [parameterByte,hb8,hb16,hb24] using h
#print axioms pre_parameter_v

theorem consistent_parameter_v (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 2=.scalar (.bits 64 p.v) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 2
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.v := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨4,16+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_v p initial q k v alpha pre i)
  simpa [hvalue] using ho
#print axioms consistent_parameter_v

theorem pre_parameter_o (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 8) :
    initial ⟨4,24+i.val⟩=integerBytes 8 p.o i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨24+i.val,by omega⟩
  have hb8 : ¬24+i.val<8 := by omega
  have hb16 : ¬24+i.val<16 := by omega
  have hb24 : ¬24+i.val<24 := by omega
  have hb32 : 24+i.val<32 := by omega
  simpa [parameterByte,hb8,hb16,hb24,hb32] using h
#print axioms pre_parameter_o

theorem consistent_parameter_o (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 3=.scalar (.bits 64 p.o) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 3
  obtain ⟨bits,rfl⟩:=unsigned64_shape value ht
  change some (⟨8,by decide,integerBytes 8 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.o := by
    apply integerBytes_injective 8
    intro i
    have h : integerBytes 8 bits i=initial ⟨4,24+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_o p initial q k v alpha pre i)
  simpa [hvalue] using ho
#print axioms consistent_parameter_o

theorem pre_parameter_m (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 4) :
    initial ⟨4,32+i.val⟩=integerBytes 4 p.m i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨32+i.val,by omega⟩
  have hb8 : ¬32+i.val<8 := by omega
  have hb16 : ¬32+i.val<16 := by omega
  have hb24 : ¬32+i.val<24 := by omega
  have hb32 : ¬32+i.val<32 := by omega
  have hb36 : 32+i.val<36 := by omega
  simpa [parameterByte,hb8,hb16,hb24,hb32,hb36] using h
#print axioms pre_parameter_m

theorem consistent_parameter_m (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 4=.scalar (.bits 32 p.m) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 4
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.m := by
    apply integerBytes_injective 4
    intro i
    have h : integerBytes 4 bits i=initial ⟨4,32+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_m p initial q k v alpha pre i)
  simpa [hvalue] using ho
#print axioms consistent_parameter_m

theorem pre_parameter_n (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 4) :
    initial ⟨4,36+i.val⟩=integerBytes 4 p.n i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨36+i.val,by omega⟩
  have hb8 : ¬36+i.val<8 := by omega
  have hb16 : ¬36+i.val<16 := by omega
  have hb24 : ¬36+i.val<24 := by omega
  have hb32 : ¬36+i.val<32 := by omega
  have hb36 : ¬36+i.val<36 := by omega
  have hb40 : 36+i.val<40 := by omega
  simpa [parameterByte,hb8,hb16,hb24,hb32,hb36,hb40] using h
#print axioms pre_parameter_n

theorem consistent_parameter_n (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 5=.scalar (.bits 32 p.n) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 5
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.n := by
    apply integerBytes_injective 4
    intro i
    have h : integerBytes 4 bits i=initial ⟨4,36+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_n p initial q k v alpha pre i)
  simpa [hvalue] using ho
#print axioms consistent_parameter_n

theorem pre_parameter_d (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 4) :
    initial ⟨4,40+i.val⟩=integerBytes 4 p.d i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨40+i.val,by omega⟩
  have hb8 : ¬40+i.val<8 := by omega
  have hb16 : ¬40+i.val<16 := by omega
  have hb24 : ¬40+i.val<24 := by omega
  have hb32 : ¬40+i.val<32 := by omega
  have hb36 : ¬40+i.val<36 := by omega
  have hb40 : ¬40+i.val<40 := by omega
  have hb44 : 40+i.val<44 := by omega
  simp only [parameterByte,hb8,hb16,hb24,hb32,hb36,hb40,hb44,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega
#print axioms pre_parameter_d

theorem consistent_parameter_d (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 6=.scalar (.bits 32 p.d) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 6
  obtain ⟨bits,rfl⟩:=unsigned32_shape value ht
  change some (⟨4,by decide,integerBytes 4 bits⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : bits=p.d := by
    apply integerBytes_injective 4
    intro i
    have h : integerBytes 4 bits i=initial ⟨4,40+i.val⟩ := by simpa [slotOffset] using hbytes i
    exact h.trans (pre_parameter_d p initial q k v alpha pre i)
  simpa [hvalue] using ho
#print axioms consistent_parameter_d

theorem pre_parameter_scale (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 4) :
    initial ⟨4,44+i.val⟩=realBytes .f32 (alpha/Real.log 2) i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨44+i.val,by omega⟩
  have hb8 : ¬44+i.val<8 := by omega
  have hb16 : ¬44+i.val<16 := by omega
  have hb24 : ¬44+i.val<24 := by omega
  have hb32 : ¬44+i.val<32 := by omega
  have hb36 : ¬44+i.val<36 := by omega
  have hb40 : ¬44+i.val<40 := by omega
  have hb44 : ¬44+i.val<44 := by omega
  simp only [parameterByte,hb8,hb16,hb24,hb32,hb36,hb40,hb44,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega
#print axioms pre_parameter_scale

theorem consistent_parameter_scale (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) :
    e.execution.oracle thread 7=.scalar (.real .f32 (alpha/Real.log 2)) := by
  obtain ⟨value,encoded,hsize,ho,ht,he,hbytes⟩ :=
    consistent_parameter_bytes p profile initial e consistent complete thread 7
  obtain ⟨x,rfl⟩:=real32_shape value ht
  change some (⟨4,by decide,realBytes .f32 x⟩ : EncodedScalar)=some encoded at he
  cases he
  have hvalue : x=alpha/Real.log 2 := by
    apply represented_real_unique .f32 (realBytes .f32 x) x (alpha/Real.log 2)
    · exact realBytes_represents .f32 x
    · intro i
      have h : realBytes .f32 x i=initial ⟨4,44+i.val⟩ := by simpa [slotOffset] using hbytes i
      exact h.trans (pre_parameter_scale p initial q k v alpha pre i)
  simpa [hvalue] using ho
#print axioms consistent_parameter_scale


noncomputable def parameterExpectedValue (p : Params) (alpha : ℝ) (slot : ParameterSlot) : Scalar :=
  match slot.val with
  | 0=>.bits 64 p.q | 1=>.bits 64 p.k | 2=>.bits 64 p.v | 3=>.bits 64 p.o
  | 4=>.bits 32 p.m | 5=>.bits 32 p.n | 6=>.bits 32 p.d | _=>.real .f32 (alpha/Real.log 2)

theorem consistent_parameter_oracle (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    e.execution.oracle thread slot.val=.scalar (parameterExpectedValue p alpha slot) := by
  fin_cases slot
  · exact consistent_parameter_q p profile initial q k v alpha pre e consistent complete thread
  · exact consistent_parameter_k p profile initial q k v alpha pre e consistent complete thread
  · exact consistent_parameter_v p profile initial q k v alpha pre e consistent complete thread
  · exact consistent_parameter_o p profile initial q k v alpha pre e consistent complete thread
  · exact consistent_parameter_m p profile initial q k v alpha pre e consistent complete thread
  · exact consistent_parameter_n p profile initial q k v alpha pre e consistent complete thread
  · exact consistent_parameter_d p profile initial q k v alpha pre e consistent complete thread
  · exact consistent_parameter_scale p profile initial q k v alpha pre e consistent complete thread

theorem consistent_parameter_registers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    (runState p profile thread (e.execution.oracle thread) 8).registers (slotDst slot)=
      some (parameterExpectedValue p alpha slot) := by
  obtain ⟨answers,ho,hstates⟩:=complete_parameter_normal_form p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  have hvalue : (answers slot).value=parameterExpectedValue p alpha slot :=
    OracleValue.scalar.inj ((ho slot).symm.trans
      (consistent_parameter_oracle p profile initial q k v alpha pre e consistent complete thread slot))
  rw [hstates 8 (by omega)]
  exact (parameter_prefix_register p thread answers slot).trans (congrArg some hvalue)
#print axioms consistent_parameter_oracle
#print axioms consistent_parameter_registers
end FlashAttention
