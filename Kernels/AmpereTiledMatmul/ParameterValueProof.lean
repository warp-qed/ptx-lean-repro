import Common.Proof
import Kernels.AmpereTiledMatmul.DirectParameterProof
namespace AmpereTiledMatmul
open PTX.Model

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


/-- The fixed launch argument represented by this parameter slot. -/
def expectedParameterValue (p : Params) (slot : ParameterSlot) : Scalar :=
  match slot.val with
  | 0=>.bits 64 p.a | 1=>.bits 64 p.b | 2=>.bits 64 p.c
  | 3=>.bits 32 p.m | 4=>.bits 32 p.n | _=>.bits 32 p.k

theorem direct_parameter_register_value (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (slot : ParameterSlot) :
    (runState p profile thread O 6).registers (slotDst slot)=some (expectedParameterValue p slot) := by
  have h:=actual_parameter_register p profile thread O slot
  have value : (parameterArguments p slot).value=expectedParameterValue p slot:=by
    fin_cases slot <;> rfl
  exact h.trans (congrArg some value)

#print axioms direct_parameter_register_value
end AmpereTiledMatmul
