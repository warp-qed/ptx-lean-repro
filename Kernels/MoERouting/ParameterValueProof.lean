import Kernels.MoERouting.MemoryRegimeProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
theorem pre_parameter_score0 (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (i : Fin 8) :
    initial ⟨3,i.val⟩=integerBytes 8 p.score0 i := by
  have hi:=i.isLt
  have h8 :  (i.val<8) := by omega
  have h16 :  (i.val<16) := by omega
  have h24 :  (i.val<24) := by omega
  have h:=pre.parameters ⟨i.val,by omega⟩
  simpa [parameterByte,h8,h16,h24] using h

theorem pre_parameter_score1 (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (i : Fin 8) :
    initial ⟨3,8+i.val⟩=integerBytes 8 p.score1 i := by
  have hi:=i.isLt
  have h8 : ¬(8+i.val<8) := by omega
  have h16 :  (8+i.val<16) := by omega
  have h24 :  (8+i.val<24) := by omega
  have h:=pre.parameters ⟨8+i.val,by omega⟩
  simpa [parameterByte,h8,h16,h24] using h

theorem pre_parameter_route (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (i : Fin 8) :
    initial ⟨3,16+i.val⟩=integerBytes 8 p.route i := by
  have hi:=i.isLt
  have h8 : ¬(16+i.val<8) := by omega
  have h16 : ¬(16+i.val<16) := by omega
  have h24 :  (16+i.val<24) := by omega
  have h:=pre.parameters ⟨16+i.val,by omega⟩
  simpa [parameterByte,h8,h16,h24] using h

theorem pre_parameter_n (p : Params) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1) (i : Fin 4) :
    initial ⟨3,24+i.val⟩=integerBytes 4 p.n i := by
  have hi:=i.isLt
  have h8 : ¬(24+i.val<8) := by omega
  have h16 : ¬(24+i.val<16) := by omega
  have h24 : ¬(24+i.val<24) := by omega
  have h:=pre.parameters ⟨24+i.val,by omega⟩
  simpa [parameterByte,h8,h16,h24] using h


end MoERouting
