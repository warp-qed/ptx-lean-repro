import Kernels.FlashAttention.Proof
namespace FlashAttention
open PTX.Model
set_option maxHeartbeats 4000000
theorem pre_parameter_q (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 8) :
    initial ⟨4,0+i.val⟩=integerBytes 8 p.q i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨0+i.val,by omega⟩
  have hb8 : 0+i.val<8 := by omega
  simpa [parameterByte,hb8] using h

theorem pre_parameter_k (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (i : Fin 8) :
    initial ⟨4,8+i.val⟩=integerBytes 8 p.k i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨8+i.val,by omega⟩
  have hb8 : ¬8+i.val<8 := by omega
  have hb16 : 8+i.val<16 := by omega
  simpa [parameterByte,hb8,hb16] using h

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
noncomputable def parameterExpectedValue (p : Params) (alpha : ℝ) (slot : ParameterSlot) : Scalar :=
  match slot.val with
  | 0=>.bits 64 p.q | 1=>.bits 64 p.k | 2=>.bits 64 p.v | 3=>.bits 64 p.o
  | 4=>.bits 32 p.m | 5=>.bits 32 p.n | 6=>.bits 32 p.d | _=>.real .f32 (alpha/Real.log 2)

noncomputable def parameterPayload (p : Params) (alpha : ℝ) (slot : ParameterSlot) : EncodedScalar :=
  match slot.val with
  | 0=>⟨8,by decide,integerBytes 8 p.q⟩
  | 1=>⟨8,by decide,integerBytes 8 p.k⟩
  | 2=>⟨8,by decide,integerBytes 8 p.v⟩
  | 3=>⟨8,by decide,integerBytes 8 p.o⟩
  | 4=>⟨4,by decide,integerBytes 4 p.m⟩
  | 5=>⟨4,by decide,integerBytes 4 p.n⟩
  | 6=>⟨4,by decide,integerBytes 4 p.d⟩
  | _=>⟨4,by decide,realBytes .f32 (alpha/Real.log 2)⟩

noncomputable def parameterArguments (p : Params) (alpha : ℝ) (slot : ParameterSlot) : ParameterArgument slot :=
  ⟨parameterExpectedValue p alpha slot,parameterPayload p alpha slot,
    by fin_cases slot <;> rfl,
    by fin_cases slot <;> rfl,
    by fin_cases slot <;> rfl⟩

theorem pre_argument_source (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat)
    (alpha : ℝ) (pre : Pre p initial q k v alpha)
    (slot : ParameterSlot) :
    argumentSource (initial:=initial) p slot (parameterArguments p alpha slot) := by
  let argument:=parameterArguments p alpha slot
  have initialBytes : ∀ i : Fin argument.encoded.size,
      argument.encoded.bytes i=initial ⟨4,slotOffset slot+i.val⟩ := by
    intro i
    fin_cases slot
    · exact (pre_parameter_q p initial q k v alpha pre i).symm
    · exact (pre_parameter_k p initial q k v alpha pre i).symm
    · exact (pre_parameter_v p initial q k v alpha pre i).symm
    · exact (pre_parameter_o p initial q k v alpha pre i).symm
    · exact (pre_parameter_m p initial q k v alpha pre i).symm
    · exact (pre_parameter_n p initial q k v alpha pre i).symm
    · exact (pre_parameter_d p initial q k v alpha pre i).symm
    · exact (pre_parameter_scale p initial q k v alpha pre i).symm
  have bound : (slotAddress p slot).offset.toNat+argument.encoded.size≤2^64 := by
    rw [argument.size]
    fin_cases slot <;> simp [slotAddress,slotOffset,slotSize]
  have actualBytes : ∀ i : Fin argument.encoded.size,
      (memory (initial:=initial) p).entryParameters
        ⟨(slotAddress p slot).space,(slotAddress p slot).offset+BitVec.ofNat 64 i.val⟩=
        some (argument.encoded.bytes i) := by
    intro i
    exact (parameter_image_byte (initial:=initial) p slot argument.encoded argument.size i).trans
      (congrArg some (initialBytes i).symm)
  have bytes:=EntryParameters.readBytes_of_image (memory (initial:=initial) p).entryParameters
    (slotAddress p slot) argument.encoded bound actualBytes
  have shape : EntryParameters.storageShape (slotType slot)=
      some ⟨argument.encoded.size,argument.encoded.positive⟩ := by fin_cases slot <;> rfl
  have decoded : EntryParameters.decodePayload (slotType slot) argument.encoded=some argument.value := by
    fin_cases slot
    · exact EntryParameters.decodePayload_unsigned .w64 p.q
    · exact EntryParameters.decodePayload_unsigned .w64 p.k
    · exact EntryParameters.decodePayload_unsigned .w64 p.v
    · exact EntryParameters.decodePayload_unsigned .w64 p.o
    · exact EntryParameters.decodePayload_unsigned .w32 p.m
    · exact EntryParameters.decodePayload_unsigned .w32 p.n
    · exact EntryParameters.decodePayload_unsigned .w32 p.d
    · exact EntryParameters.decodePayload_float .f32 (alpha/Real.log 2)
  change EntryParameters.readValue (memory (initial:=initial) p).entryParameters
    (slotAddress p slot) (slotType slot)=some (argument.value,argument.encoded)
  unfold EntryParameters.readValue
  rw [shape]
  dsimp only [bind,Option.bind]
  rw [bytes]
  dsimp only [bind,Option.bind]
  rw [decoded]
  all_goals rfl


#print axioms pre_argument_source
end FlashAttention
