import Common.PTX.Base.Layouts.Swizzle
namespace PTX.Model

/-- The 32-byte mode toggles only address bit four. The address remains in
the same aligned 32-byte sector, for arbitrary 64-bit input addresses. -/
theorem swizzle32_sector (address : BitVec 64) :
    (swizzle16 .b32 address).toNat/32=address.toNat/32 := by
  have shifted : swizzle16 .b32 address >>> 5=address >>> 5 := by
    simp [swizzle16,Swizzle16Mode.sourceMask,BitVec.ushiftRight_xor_distrib,
      BitVec.ushiftRight_and_distrib]
  have numbers:=congrArg BitVec.toNat shifted
  simpa only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] using numbers

theorem swizzle32_aligned_interval (address : BitVec 64) (base size : Nat)
    (baseAligned : base%32=0) (sizeAligned : size%32=0)
    (lower : base ≤ address.toNat) (upper : address.toNat < base+size) :
    base ≤ (swizzle16 .b32 address).toNat ∧
      (swizzle16 .b32 address).toNat < base+size := by
  have sector:=swizzle32_sector address
  omega

theorem swizzle32_even (address : BitVec 64) (aligned : address.toNat%2=0) :
    (swizzle16 .b32 address).toNat%2=0 := by
  have preserved : swizzle16 .b32 address &&& 1#64=address &&& 1#64 := by
    simp [swizzle16,bitvec_xor_and_right,BitVec.ushiftRight_and_distrib,
      Swizzle16Mode.sourceMask,BitVec.and_assoc]
  have numbers:=congrArg BitVec.toNat preserved
  change (swizzle16 .b32 address).toNat &&& 1=address.toNat &&& 1 at numbers
  simpa only [Nat.and_one_is_mod,aligned] using numbers

#print axioms swizzle32_sector
#print axioms swizzle32_aligned_interval
#print axioms swizzle32_even
end PTX.Model
