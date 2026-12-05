import Kernels.Elementwise.DirectParameterProof

namespace Elementwise
open PTX.Model
set_option maxHeartbeats 2000000

theorem pre_parameter_x (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 8) :
    initial ⟨2,i.val⟩=integerBytes 8 p.x i := by
  have hi:=i.isLt
  have h:=pre.parameterBytes ⟨i.val,by omega⟩
  simpa [parameterByte,hi] using h

theorem pre_parameter_y (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 8) :
    initial ⟨2,8+i.val⟩=integerBytes 8 p.y i := by
  have hi:=i.isLt
  have h8 : ¬8+i.val<8:=by omega
  have h16 : 8+i.val<16:=by omega
  have h:=pre.parameterBytes ⟨8+i.val,by omega⟩
  simpa [parameterByte,h8,h16] using h

theorem pre_parameter_n (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 4) :
    initial ⟨2,16+i.val⟩=integerBytes 4 p.n i := by
  have hi:=i.isLt
  have h8 : ¬16+i.val<8:=by omega
  have h16 : ¬16+i.val<16:=by omega
  have h20 : 16+i.val<20:=by omega
  have h:=pre.parameterBytes ⟨16+i.val,by omega⟩
  simpa [parameterByte,h8,h16,h20] using h

theorem pre_parameter_alpha (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 4) :
    initial ⟨2,20+i.val⟩=realBytes .f32 alpha i := by
  have hi:=i.isLt
  have h8 : ¬20+i.val<8:=by omega
  have h16 : ¬20+i.val<16:=by omega
  have h20 : ¬20+i.val<20:=by omega
  have h24 : 20+i.val<24:=by omega
  have h:=pre.parameterBytes ⟨20+i.val,by omega⟩
  have heq : initial ⟨2,20+i.val⟩=realBytes .f32 alpha ⟨i.val,by change i.val<4;exact i.isLt⟩ := by
    simpa [parameterByte,h8,h16,h20,h24] using h
  exact heq.trans (congrArg (realBytes .f32 alpha) (Fin.ext rfl))

theorem pre_parameter_beta (p : Params) (initial : InitialMemory) (xs : Fin p.n.toNat → ℝ)
    (alpha beta : ℝ) (pre : Pre p initial xs alpha beta) (i : Fin 4) :
    initial ⟨2,24+i.val⟩=realBytes .f32 beta i := by
  have hi:=i.isLt
  have h8 : ¬24+i.val<8:=by omega
  have h16 : ¬24+i.val<16:=by omega
  have h20 : ¬24+i.val<20:=by omega
  have h24 : ¬24+i.val<24:=by omega
  have h:=pre.parameterBytes ⟨24+i.val,by omega⟩
  have heq : initial ⟨2,24+i.val⟩=realBytes .f32 beta ⟨i.val,by change i.val<4;exact i.isLt⟩ := by
    simpa [parameterByte,h8,h16,h20,h24] using h
  exact heq.trans (congrArg (realBytes .f32 beta) (Fin.ext rfl))

noncomputable def parameterArguments (p : Params) (alpha beta : ℝ)
    (slot : ParameterSlot) : ParameterArgument slot :=
  match slot with
  | ⟨0,_⟩=>⟨.bits 64 p.x,⟨8,by decide,integerBytes 8 p.x⟩,rfl,rfl,rfl⟩
  | ⟨1,_⟩=>⟨.bits 64 p.y,⟨8,by decide,integerBytes 8 p.y⟩,rfl,rfl,rfl⟩
  | ⟨2,_⟩=>⟨.bits 32 p.n,⟨4,by decide,integerBytes 4 p.n⟩,rfl,rfl,rfl⟩
  | ⟨3,_⟩=>⟨.real .f32 alpha,⟨4,by decide,realBytes .f32 alpha⟩,rfl,rfl,rfl⟩
  | ⟨4,_⟩=>⟨.real .f32 beta,⟨4,by decide,realBytes .f32 beta⟩,rfl,rfl,rfl⟩
  | ⟨n+5,h⟩=>False.elim (by omega)


theorem pre_argument_source (p : Params) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (slot : ParameterSlot) :
    argumentSource (initial:=initial) p slot (parameterArguments p alpha beta slot) := by
  let argument:=parameterArguments p alpha beta slot
  have initialBytes : ∀ i : Fin argument.encoded.size,
      argument.encoded.bytes i=initial ⟨2,slotOffset slot+i.val⟩ := by
    intro i
    fin_cases slot
    · simpa only [argument,parameterArguments,slotOffset,Nat.zero_add] using (pre_parameter_x p initial xs alpha beta pre i).symm
    · simpa only [argument,parameterArguments,slotOffset,Nat.zero_add] using (pre_parameter_y p initial xs alpha beta pre i).symm
    · simpa only [argument,parameterArguments,slotOffset,Nat.zero_add] using (pre_parameter_n p initial xs alpha beta pre i).symm
    · simpa only [argument,parameterArguments,slotOffset,Nat.zero_add] using (pre_parameter_alpha p initial xs alpha beta pre i).symm
    · simpa only [argument,parameterArguments,slotOffset,Nat.zero_add] using (pre_parameter_beta p initial xs alpha beta pre i).symm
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
    · exact EntryParameters.decodePayload_unsigned .w64 p.x
    · exact EntryParameters.decodePayload_unsigned .w64 p.y
    · exact EntryParameters.decodePayload_unsigned .w32 p.n
    · exact EntryParameters.decodePayload_float .f32 alpha
    · exact EntryParameters.decodePayload_float .f32 beta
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
end Elementwise
