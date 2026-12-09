import Kernels.AmpereTiledMatmul.ComponentInputCoordinatesProof
import Common.Proof.Execution.Collectives.LdMatrixValueRules
namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem pre_input_a_element_byte (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (row : Fin p.m.toNat) (k : Fin p.k.toNat) (byte : Fin 2) :
    initial ⟨0,2*(row.val*p.k.toNat+k.val)+byte.val⟩=realBytes .f16 (a row k) byte := by
  let cell:=row.val*p.k.toNat+k.val
  have positive : 0< p.k.toNat:=by have bound:=k.isLt;omega
  have multiplied : (row.val+1)*p.k.toNat≤p.m.toNat*p.k.toNat:=
    Nat.mul_le_mul_right p.k.toNat (by omega)
  have cellBound : cell<p.m.toNat*p.k.toNat:=by
    simp only [Nat.add_mul,one_mul] at multiplied
    dsimp [cell]
    omega
  have offsetBound : 2*cell+byte.val<2*(p.m.toNat*p.k.toNat):=by omega
  have byteQuotient : (2*cell+byte.val)/2=cell:=by omega
  have byteRemainder : (2*cell+byte.val)%2=byte.val:=by omega
  have rowQuotient : cell/p.k.toNat=row.val:=by
    apply (Nat.div_eq_iff positive).mpr
    constructor
    · dsimp [cell];omega
    · dsimp [cell]
      omega
  have kRemainder : cell%p.k.toNat=k.val:=by
    dsimp [cell]
    simp [Nat.add_mod,Nat.mod_eq_of_lt k.isLt]
  have known:=pre.inputA ⟨2*cell+byte.val,offsetBound⟩
  simpa only [matrixByte,FloatFormat.bytes,Fin.val_mk,Bool.false_eq_true,reduceIte,
    byteQuotient,byteRemainder,rowQuotient,kRemainder] using known

theorem pre_input_b_element_byte (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (k : Fin p.k.toNat) (column : Fin p.n.toNat) (byte : Fin 2) :
    initial ⟨1,2*(column.val*p.k.toNat+k.val)+byte.val⟩=realBytes .f16 (b k column) byte := by
  let cell:=column.val*p.k.toNat+k.val
  have positive : 0< p.k.toNat:=by have bound:=k.isLt;omega
  have multiplied : (column.val+1)*p.k.toNat≤p.n.toNat*p.k.toNat:=
    Nat.mul_le_mul_right p.k.toNat (by omega)
  have cellBound : cell< p.k.toNat*p.n.toNat:=by
    rw [Nat.mul_comm p.k.toNat p.n.toNat]
    simp only [Nat.add_mul,one_mul] at multiplied
    dsimp [cell]
    omega
  have offsetBound : 2*cell+byte.val<2*(p.k.toNat*p.n.toNat):=by omega
  have byteQuotient : (2*cell+byte.val)/2=cell:=by omega
  have byteRemainder : (2*cell+byte.val)%2=byte.val:=by omega
  have columnQuotient : cell/p.k.toNat=column.val:=by
    apply (Nat.div_eq_iff positive).mpr
    constructor
    · dsimp [cell];omega
    · dsimp [cell]
      omega
  have kRemainder : cell%p.k.toNat=k.val:=by
    dsimp [cell]
    simp [Nat.add_mod,Nat.mod_eq_of_lt k.isLt]
  have known:=pre.inputB ⟨2*cell+byte.val,offsetBound⟩
  simpa only [matrixByte,FloatFormat.bytes,Fin.val_mk,ite_true,
    byteQuotient,byteRemainder,columnQuotient,kRemainder] using known

#print axioms pre_input_a_element_byte
#print axioms pre_input_b_element_byte
end AmpereTiledMatmul.Verification
