import Common.PTX.Base.Layouts.WgmmaDescriptor

namespace PTX.Model

inductive WgmmaMajor where
  | k | mn
  deriving DecidableEq, Repr

/-- Element sizes used by the byte-address canonical layouts. Sub-byte
formats require their own packed-element rules rather than rounding to bytes. -/
inductive WgmmaElementSize where
  | b8 | b16 | b32
  deriving DecidableEq, Repr

def WgmmaElementSize.bytes : WgmmaElementSize → Nat
  | .b8 => 1 | .b16 => 2 | .b32 => 4

def Swizzle16Mode.widthBytes : Swizzle16Mode → Nat
  | .none => 16 | .b32 => 32 | .b64 => 64 | .b128 => 128

/-- PTX §9.7.17.5.1.2.1.3 canonical layout BEFORE XOR swizzling, expressed in
bytes. leading/stride are already decoded byte offsets, not descriptor units.
mn is A's row or B's column. k is the reduction coordinate.
This does not assert an actual shared address for a swizzled descriptor:
pattern origin and nonzero descriptor.base must still be interpreted. -/
def wgmmaCanonicalByteOffset (element : WgmmaElementSize) (major : WgmmaMajor)
    (mode : Swizzle16Mode) (leading stride mn k : Nat) : Nat :=
  let bytes := element.bytes
  let t := 16 / bytes
  match major, mode with
  | .k, .none =>
      (mn % 8) * 16 + (mn / 8) * stride +
        (k % t) * bytes + (k / t) * leading
  | .mn, .none =>
      (mn % t) * bytes + (mn / t) * stride +
        (k % 8) * 16 + (k / 8) * leading
  | .k, mode =>
      (mn % 8) * mode.widthBytes + (mn / 8) * stride + k * bytes
  | .mn, mode =>
      let q := mode.widthBytes / 16
      (mn % (t*q)) * bytes + (mn / (t*q)) * leading +
        (k % 8) * mode.widthBytes + (k / 8) * stride

/-- The unswizzled case has an unambiguous byte-address calculation. The
unbounded natural result preserves overflow information for access checking. -/
def wgmmaUnswizzledByteAddress (descriptor : WgmmaDescriptor)
    (element : WgmmaElementSize) (major : WgmmaMajor) (mn k : Nat) : Nat :=
  descriptor.startBytes.toNat +
    wgmmaCanonicalByteOffset element major .none
      descriptor.leadingBytes.toNat descriptor.strideBytes.toNat mn k

theorem wgmma_canonical_origin (element : WgmmaElementSize) (major : WgmmaMajor)
    (mode : Swizzle16Mode) (leading stride : Nat) :
    wgmmaCanonicalByteOffset element major mode leading stride 0 0 = 0 := by
  cases element <;> cases major <;> cases mode <;>
    simp [wgmmaCanonicalByteOffset, WgmmaElementSize.bytes, Swizzle16Mode.widthBytes]

theorem wgmma_unswizzled_origin (descriptor : WgmmaDescriptor)
    (element : WgmmaElementSize) (major : WgmmaMajor) :
    wgmmaUnswizzledByteAddress descriptor element major 0 0 =
      descriptor.startBytes.toNat := by
  simp [wgmmaUnswizzledByteAddress, wgmma_canonical_origin]

/-- Transpose immediate interpretation from §9.7.17.5.1.2. -/
def wgmmaMajorFromTranspose : Bool → WgmmaMajor
  | false => .k
  | true => .mn



/-- A byte permutation whose repeating pattern begins at origin.
The descriptor's start field is a raw (pre-swizzle) address, as exposed by
CuTe raw_pointer_cast(swizzle_ptr). It is not the first dereferenced address. -/
def wgmmaPatternPermutation (mode : Swizzle16Mode)
    (patternOrigin address : BitVec 64) : BitVec 64 :=
  patternOrigin + swizzle16 mode (address - patternOrigin)

theorem wgmma_pattern_permutation_involution (mode : Swizzle16Mode)
    (origin address : BitVec 64) :
    wgmmaPatternPermutation mode origin (wgmmaPatternPermutation mode origin address) =
      address := by
  have hcancel : origin + swizzle16 mode (address - origin) - origin =
      swizzle16 mode (address - origin) := by
    rw [BitVec.add_comm origin, BitVec.add_sub_cancel]
  simp only [wgmmaPatternPermutation, hcancel, swizzle16_involution]
  rw [BitVec.add_comm origin, BitVec.sub_add_cancel]

/-- Representative of the encoded pattern-origin row. The nonzero-base
interpretation is inferred from the ISA repeating-pattern description;
it still requires semantic review and is not a hardware inclusion theorem. -/
def wgmmaEncodedPatternOrigin (base : BitVec 3) : BitVec 64 :=
  BitVec.ofNat 64 (128 * base.toNat)

/-- Add the canonical BYTE offset to the raw descriptor start, then apply the
position-dependent layout. There is no unswizzle of start: CuTe's descriptor
constructor uses raw_pointer_cast, while dereference applies the swizzle.
All base field values are retained rather than restricting inputs to zero. -/
def wgmmaAddressFromOffset (mode : Swizzle16Mode) (base : BitVec 3)
    (start offset : BitVec 64) : BitVec 64 :=
  wgmmaPatternPermutation mode (wgmmaEncodedPatternOrigin base) (start + offset)

def wgmmaOperandByteAddress (descriptor : WgmmaDescriptor)
    (element : WgmmaElementSize) (major : WgmmaMajor) (mn k : Nat) : BitVec 64 :=
  let fields := descriptor.fields
  let offset := wgmmaCanonicalByteOffset element major fields.swizzle
    descriptor.leadingBytes.toNat descriptor.strideBytes.toNat mn k
  wgmmaAddressFromOffset fields.swizzle fields.base
    descriptor.startBytes (BitVec.ofNat 64 offset)

theorem wgmma_address_base_zero (mode : Swizzle16Mode)
    (start offset : BitVec 64) :
    wgmmaAddressFromOffset mode 0#3 start offset = swizzle16 mode (start + offset) := by
  simp [wgmmaAddressFromOffset, wgmmaEncodedPatternOrigin, wgmmaPatternPermutation]

theorem wgmma_pattern_none (origin address : BitVec 64) :
    wgmmaPatternPermutation .none origin address = address := by
  simp only [wgmmaPatternPermutation, swizzle16, Swizzle16Mode.sourceMask,
    BitVec.and_zero, BitVec.zero_ushiftRight, BitVec.xor_zero]
  rw [BitVec.add_comm origin, BitVec.sub_add_cancel]

theorem wgmma_address_none (base : BitVec 3) (start offset : BitVec 64) :
    wgmmaAddressFromOffset .none base start offset = start + offset :=
  wgmma_pattern_none _ _

theorem wgmma_operand_address_origin (descriptor : WgmmaDescriptor)
    (element : WgmmaElementSize) (major : WgmmaMajor) :
    wgmmaOperandByteAddress descriptor element major 0 0 =
      wgmmaPatternPermutation descriptor.fields.swizzle
        (wgmmaEncodedPatternOrigin descriptor.fields.base) descriptor.startBytes := by
  simp only [wgmmaOperandByteAddress, wgmma_canonical_origin, wgmmaAddressFromOffset]
  change wgmmaPatternPermutation _ _ (descriptor.startBytes + 0#64) = _
  rw [BitVec.add_zero]

end PTX.Model
