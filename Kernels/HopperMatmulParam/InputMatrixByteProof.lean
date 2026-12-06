import Kernels.HopperMatmulParam.Kernel
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem pre_input_a_element_byte (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (row : Fin 64) (k : Fin (inner p)) (byte : Fin 2) :
    initial ⟨0,2*(row.val*inner p+k.val)+byte.val⟩=realBytes .f16 (a row k) byte := by
  let cell:=row.val*inner p+k.val
  have positive : 0< inner p:=by have bound:=k.isLt;omega
  have multiplied : (row.val+1)*inner p≤64*inner p:=
    Nat.mul_le_mul_right (inner p) (by omega)
  have cellBound : cell<64*inner p:=by
    simp only [Nat.add_mul,one_mul] at multiplied
    dsimp [cell]
    omega
  have offsetBound : 2*cell+byte.val<2*(64*inner p):=by omega
  have byteQuotient : (2*cell+byte.val)/2=cell:=by omega
  have byteRemainder : (2*cell+byte.val)%2=byte.val:=by omega
  have rowQuotient : cell/inner p=row.val:=by
    apply (Nat.div_eq_iff positive).mpr
    constructor
    · dsimp [cell];omega
    · dsimp [cell]
      omega
  have kRemainder : cell%inner p=k.val:=by
    dsimp [cell]
    simp [Nat.add_mod,Nat.mod_eq_of_lt k.isLt]
  have known:=pre.inputA ⟨2*cell+byte.val,offsetBound⟩
  simpa only [matrixByte,FloatFormat.bytes,Fin.val_mk,Bool.false_eq_true,reduceIte,
    byteQuotient,byteRemainder,rowQuotient,kRemainder] using known

theorem pre_input_b_element_byte (p : Params) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (k : Fin (inner p)) (column : Fin 8) (byte : Fin 2) :
    initial ⟨1,2*(column.val*inner p+k.val)+byte.val⟩=realBytes .f16 (b k column) byte := by
  let cell:=column.val*inner p+k.val
  have positive : 0< inner p:=by have bound:=k.isLt;omega
  have multiplied : (column.val+1)*inner p≤8*inner p:=
    Nat.mul_le_mul_right (inner p) (by omega)
  have cellBound : cell< inner p*8:=by
    rw [Nat.mul_comm (inner p) 8]
    simp only [Nat.add_mul,one_mul] at multiplied
    dsimp [cell]
    omega
  have offsetBound : 2*cell+byte.val<2*(inner p*8):=by omega
  have byteQuotient : (2*cell+byte.val)/2=cell:=by omega
  have byteRemainder : (2*cell+byte.val)%2=byte.val:=by omega
  have columnQuotient : cell/inner p=column.val:=by
    apply (Nat.div_eq_iff positive).mpr
    constructor
    · dsimp [cell];omega
    · dsimp [cell]
      omega
  have kRemainder : cell%inner p=k.val:=by
    dsimp [cell]
    simp [Nat.add_mod,Nat.mod_eq_of_lt k.isLt]
  have known:=pre.inputB ⟨2*cell+byte.val,offsetBound⟩
  simpa only [matrixByte,FloatFormat.bytes,Fin.val_mk,ite_true,
    byteQuotient,byteRemainder,columnQuotient,kRemainder] using known

#print axioms pre_input_a_element_byte
#print axioms pre_input_b_element_byte
end HopperMatmulParam
