import Common.PTX.WgmmaDescriptor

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

end PTX.Model
