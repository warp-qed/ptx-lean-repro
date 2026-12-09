import Common.PTX.Base.Layouts.Swizzle

namespace PTX.Model

/-- Raw 64-bit descriptor is retained. Reserved/unassigned bits are not
mistakenly reinterpreted as tcgen05 fields or discarded by the decoder. -/
structure WgmmaDescriptor where
  raw : BitVec 64
  deriving DecidableEq, Repr

structure WgmmaDescriptorFields where
  start : BitVec 14
  leading : BitVec 14
  stride : BitVec 14
  base : BitVec 3
  mode : BitVec 2
  deriving DecidableEq, Repr

def WgmmaDescriptor.fields (descriptor : WgmmaDescriptor) : WgmmaDescriptorFields :=
  ⟨descriptor.raw.extractLsb' 0 14,
   descriptor.raw.extractLsb' 16 14,
   descriptor.raw.extractLsb' 32 14,
   descriptor.raw.extractLsb' 49 3,
   descriptor.raw.extractLsb' 62 2⟩

/-- Encoding creates zero reserved bits. Decoding arbitrary descriptors keeps
the original raw word available; this constructor does not restrict all inputs. -/
def WgmmaDescriptor.encode (fields : WgmmaDescriptorFields) : WgmmaDescriptor :=
  ⟨fields.mode ++ 0#10 ++ fields.base ++ 0#3 ++ fields.stride ++
    0#2 ++ fields.leading ++ 0#2 ++ fields.start⟩

def descriptorEncodeBytes (byteOffset : BitVec 64) : BitVec 14 :=
  byteOffset.extractLsb' 4 14

def descriptorDecodeBytes (field : BitVec 14) : BitVec 64 :=
  field.zeroExtend 64 <<< 4

def WgmmaDescriptor.startBytes (descriptor : WgmmaDescriptor) : BitVec 64 :=
  descriptorDecodeBytes descriptor.fields.start

def WgmmaDescriptor.leadingBytes (descriptor : WgmmaDescriptor) : BitVec 64 :=
  descriptorDecodeBytes descriptor.fields.leading

def WgmmaDescriptor.strideBytes (descriptor : WgmmaDescriptor) : BitVec 64 :=
  descriptorDecodeBytes descriptor.fields.stride

/-- Numeric mode codes are those of PTX 9.4's WGMMA descriptor, not the
different tcgen05 descriptor codes. -/
def WgmmaDescriptorFields.swizzle (fields : WgmmaDescriptorFields) : Swizzle16Mode :=
  match fields.mode.toNat with
  | 0 => .none
  | 1 => .b128
  | 2 => .b64
  | _ => .b32

theorem wgmma_descriptor_fields_roundtrip (fields : WgmmaDescriptorFields) :
    (WgmmaDescriptor.encode fields).fields = fields := by
  cases fields
  simp only [WgmmaDescriptor.encode, WgmmaDescriptor.fields,
    WgmmaDescriptorFields.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    repeat first
      | rw [BitVec.extractLsb'_append_eq_of_add_le (by decide)]
      | rw [BitVec.extractLsb'_append_eq_of_le (by decide)]
    exact BitVec.extractLsb'_eq_self

/-- ISA encoding drops the low four BYTE-address bits, so 16 bytes encodes as
one. It does not mean a 16-bit/half element encodes as one. -/
theorem descriptor_sixteen_bytes_encodes_one :
    descriptorEncodeBytes 16#64 = 1#14 := by decide

theorem descriptor_one_decodes_sixteen_bytes :
    descriptorDecodeBytes 1#14 = 16#64 := by decide

/-- Extracting the encoded field after expanding its byte unit loses no bits. -/
theorem descriptor_byte_unit_roundtrip (field : BitVec 14) :
    descriptorEncodeBytes (descriptorDecodeBytes field) = field := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h64 : 4 + i < 64 := by omega
  have h4 : ¬4 + i < 4 := by omega
  simp [descriptorEncodeBytes, descriptorDecodeBytes,
    hi, h64, h4]


def Swizzle16Mode.patternBytes : Swizzle16Mode → Nat
  | .none => 1 | .b32 => 256 | .b64 => 512 | .b128 => 1024

/-- The documented base-field encoding from a known repeating-pattern start.
The aligned-boundary case is explicit; it is not replaced by the bare bit
extraction formula (which differs for 32/64B modes at some boundaries).
Finding that origin from an arbitrary raw descriptor is a separate obligation. -/
def wgmmaBaseFromPatternStart (mode : Swizzle16Mode) (patternStart : Nat) :
    Option (BitVec 3) :=
  match mode with
  | .none => none
  | mode => some (if patternStart % mode.patternBytes = 0 then 0#3
      else BitVec.ofNat 3 ((patternStart / 128) % 8))

end PTX.Model
