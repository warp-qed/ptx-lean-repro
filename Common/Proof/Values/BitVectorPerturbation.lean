import Common.PTX.Base.Layouts.WgmmaLayout

namespace PTX.Model
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

/-- XOR of a mask confined to the low seven bits changes a word by an
amount determined only by those seven bits. The subtraction remains a
64-bit subtraction, including negative changes represented modulo 2^64. -/
theorem xor_low_seven_change (x y mask : BitVec 64)
    (small : mask.toNat < 128)
    (sameLow : x.toNat % 128 = y.toNat % 128) :
    (x ^^^ mask) - x = (y ^^^ mask) - y := by
  have maskQuotient : mask.toNat / 128 = 0 := Nat.div_eq_of_lt small
  have xQuotient : (x.toNat ^^^ mask.toNat) / 128 = x.toNat / 128 := by
    simpa only [show (2:Nat)^7=128 from rfl,maskQuotient,Nat.xor_zero] using
      (Nat.xor_div_two_pow (a:=x.toNat) (b:=mask.toNat) (n:=7))
  have yQuotient : (y.toNat ^^^ mask.toNat) / 128 = y.toNat / 128 := by
    simpa only [show (2:Nat)^7=128 from rfl,maskQuotient,Nat.xor_zero] using
      (Nat.xor_div_two_pow (a:=y.toNat) (b:=mask.toNat) (n:=7))
  have sameResultLow : (x.toNat ^^^ mask.toNat)%128 =
      (y.toNat ^^^ mask.toNat)%128 := by
    calc
      (x.toNat ^^^ mask.toNat)%128 =
          (x.toNat%128) ^^^ (mask.toNat%128) := Nat.xor_mod_two_pow (n:=7)
      _ = (y.toNat%128) ^^^ (mask.toNat%128) := by rw [sameLow]
      _ = (y.toNat ^^^ mask.toNat)%128 := (Nat.xor_mod_two_pow (n:=7)).symm
  apply BitVec.eq_of_toNat_eq
  have hx:=x.isLt
  have hy:=y.isLt
  have hxm:=(x ^^^ mask).isLt
  have hym:=(y ^^^ mask).isLt
  simp only [BitVec.toNat_sub,BitVec.toNat_xor] at *
  omega

/-- Cancellation of the high part is algebraic; it does not require a
64-bit SAT certificate for a chain of additions and subtractions. -/
theorem add_relative_xor_eq_change (origin address mask : BitVec 64) :
    origin + ((address-origin) ^^^ mask) =
      address + (((address-origin) ^^^ mask) - (address-origin)) := by
  have cancel : origin + (address-origin) = address := by
    rw [BitVec.add_comm,BitVec.sub_add_cancel]
  calc
    origin + ((address-origin) ^^^ mask) =
        (((address-origin) ^^^ mask)-(address-origin))+
          (origin+(address-origin)) := by
      rw [BitVec.add_comm origin (address-origin),←BitVec.add_assoc,
        BitVec.sub_add_cancel,BitVec.add_comm]
    _ = address + (((address-origin) ^^^ mask)-(address-origin)) := by
      rw [cancel,BitVec.add_comm]

#print axioms xor_low_seven_change
#print axioms add_relative_xor_eq_change
/-- A mask confined to low bits cannot observe higher address bits. -/
theorem nat_and_eq_of_same_low (x y mask bits : Nat)
    (small : mask < 2^bits) (sameLow : x%2^bits=y%2^bits) :
    x &&& mask = y &&& mask := by
  calc
    x &&& mask = (x &&& mask)%2^bits :=
      (Nat.mod_eq_of_lt (Nat.and_lt_two_pow x small)).symm
    _ = (x%2^bits) &&& (mask%2^bits) := Nat.and_mod_two_pow
    _ = (y%2^bits) &&& (mask%2^bits) := by rw [sameLow]
    _ = (y &&& mask)%2^bits := Nat.and_mod_two_pow.symm
    _ = y &&& mask := Nat.mod_eq_of_lt (Nat.and_lt_two_pow y small)

#print axioms nat_and_eq_of_same_low

end PTX.Model
