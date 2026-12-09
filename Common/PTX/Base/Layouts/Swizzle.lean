import Std

namespace PTX.Model

/-- Modes whose XOR unit is a 16-byte sector. Values here are byte addresses,
never element indices or bit offsets. WGMMA uses these three swizzled modes;
other TMA atomicity/interleave modes require distinct address definitions. -/
inductive Swizzle16Mode where
  | none | b32 | b64 | b128
  deriving DecidableEq, Repr

def Swizzle16Mode.sourceMask : Swizzle16Mode → BitVec 64
  | .none => 0#64
  | .b32 => 0x80#64
  | .b64 => 0x180#64
  | .b128 => 0x380#64

def Swizzle16Mode.targetMask (mode : Swizzle16Mode) : BitVec 64 :=
  mode.sourceMask >>> 3

/-- CuTe Swizzle<B,4,3> expressed in BYTE units. This pure permutation does
not yet decode a WGMMA descriptor's pattern origin/base-offset fields. -/
def swizzle16 (mode : Swizzle16Mode) (byteAddress : BitVec 64) : BitVec 64 :=
  byteAddress ^^^ ((byteAddress &&& mode.sourceMask) >>> 3)

theorem bitvec_xor_and_right (a b mask : BitVec 64) :
    (a ^^^ b) &&& mask = (a &&& mask) ^^^ (b &&& mask) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor]
  cases a.getLsbD i <;> cases b.getLsbD i <;> cases mask.getLsbD i <;> rfl

theorem swizzle16_disjoint_masks (mode : Swizzle16Mode) :
    mode.targetMask &&& mode.sourceMask = 0#64 := by
  cases mode <;> decide

theorem swizzle16_source_bits (mode : Swizzle16Mode) (address : BitVec 64) :
    swizzle16 mode address &&& mode.sourceMask = address &&& mode.sourceMask := by
  unfold swizzle16
  rw [bitvec_xor_and_right, BitVec.ushiftRight_and_distrib, BitVec.and_assoc]
  change (address &&& mode.sourceMask) ^^^
    ((address >>> 3) &&& (mode.targetMask &&& mode.sourceMask)) =
      address &&& mode.sourceMask
  simp [swizzle16_disjoint_masks]

theorem swizzle16_involution (mode : Swizzle16Mode) (address : BitVec 64) :
    swizzle16 mode (swizzle16 mode address) = address := by
  change swizzle16 mode address ^^^
    ((swizzle16 mode address &&& mode.sourceMask) >>> 3) = address
  rw [swizzle16_source_bits]
  simp only [swizzle16, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem swizzle16_injective (mode : Swizzle16Mode) (x y : BitVec 64)
    (h : swizzle16 mode x = swizzle16 mode y) : x = y := by
  have h' := congrArg (swizzle16 mode) h
  simpa only [swizzle16_involution] using h'

theorem swizzle16_keeps_byte_within_sector (mode : Swizzle16Mode)
    (address : BitVec 64) :
    swizzle16 mode address &&& 0xf#64 = address &&& 0xf#64 := by
  have hmask : mode.targetMask &&& (0xf#64) = 0#64 := by
    cases mode <;> decide
  unfold swizzle16
  rw [bitvec_xor_and_right, BitVec.ushiftRight_and_distrib, BitVec.and_assoc]
  change (address &&& 0xf#64) ^^^ ((address >>> 3) &&& (mode.targetMask &&& 0xf#64)) =
    address &&& 0xf#64
  rw [hmask, BitVec.and_zero, BitVec.xor_zero]

end PTX.Model
