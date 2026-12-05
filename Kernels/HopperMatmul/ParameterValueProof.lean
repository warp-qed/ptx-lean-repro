import Kernels.HopperMatmul.ParameterReadGraphProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
theorem pre_parameter_mapA (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,0+i.val⟩=integerBytes 8 p.mapA i := by
  have hi:=i.isLt
  have h:=pre.parameters ⟨0+i.val,by omega⟩
  have h8 : 0+i.val<8 := by omega
  have h16 : 0+i.val<16 := by omega
  have h24 : 0+i.val<24 := by omega
  simp only [parameterByte,h8,h16,h24,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem pre_parameter_mapB (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,8+i.val⟩=integerBytes 8 p.mapB i := by
  have hi:=i.isLt
  have h:=pre.parameters ⟨8+i.val,by omega⟩
  have h8 : ¬8+i.val<8 := by omega
  have h16 : 8+i.val<16 := by omega
  have h24 : 8+i.val<24 := by omega
  simp only [parameterByte,h8,h16,h24,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem pre_parameter_output (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (i : Fin 8) :
    initial ⟨3,16+i.val⟩=integerBytes 8 p.c i := by
  have hi:=i.isLt
  have h:=pre.parameters ⟨16+i.val,by omega⟩
  have h8 : ¬16+i.val<8 := by omega
  have h16 : ¬16+i.val<16 := by omega
  have h24 : 16+i.val<24 := by omega
  simp only [parameterByte,h8,h16,h24,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega

theorem pre_parameter_tripCount (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8)
    (pre : Pre p initial a b) (i : Fin 4) :
    initial ⟨3,24+i.val⟩=integerBytes 4 p.slices i := by
  have hi:=i.isLt
  have h:=pre.parameters ⟨24+i.val,by omega⟩
  have h8 : ¬24+i.val<8 := by omega
  have h16 : ¬24+i.val<16 := by omega
  have h24 : ¬24+i.val<24 := by omega
  simp only [parameterByte,h8,h16,h24,↓reduceDIte] at h
  rw [h]
  congr 1
  apply Fin.ext
  dsimp
  omega
end HopperMatmul
