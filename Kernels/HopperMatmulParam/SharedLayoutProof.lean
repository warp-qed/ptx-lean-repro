-- Reuses the checked application layout mathematics; only the variant namespace changes.
import Common.PTX.Base.Layouts.WgmmaLayout
import Common.PTX.Base.Layouts.TensorMap

namespace HopperMatmulParam
open PTX.Model

/-- Application tile: K-contiguous half elements, 32 bytes per shared row.
A has 64 rows; B is stored K-contiguous by output column and has 8 rows. -/
def tileMap (globalBase : BitVec 64) (reduction rows : Nat) : TensorMap2D :=
  { element := .f16, base := globalBase, width := reduction, height := rows,
    pitch := 2 * reduction, boxWidth := 16, boxHeight := rows,
    stepY := 1, swizzle := .b32 }

/-- The chosen 32B-swizzled K-major descriptor has 256-byte stride across
eight rows. The start field is in 16-byte units. Leading is the encoded
unit 1; it is not used for this K-major swizzled layout. -/
def tileDescriptor (start : BitVec 14) : WgmmaDescriptor :=
  WgmmaDescriptor.encode
    { start := start, leading := 1#14, stride := 16#14, base := 0#3, mode := 3#2 }

theorem canonical_tile_offset (row column : Nat) :
    wgmmaCanonicalByteOffset .b16 .k .b32 16 256 row column =
      row * 32 + column * 2 := by
  simp only [wgmmaCanonicalByteOffset, WgmmaElementSize.bytes,
    Swizzle16Mode.widthBytes]
  omega

/-- Exact equality of TMA's destination address and WGMMA's operand address,
for every logical element of the tile. This is an address lemma, not an
assumption that the actual data transfer or synchronization is correct. -/
theorem tma_wgmma_tile_address (start : BitVec 14) (globalBase : BitVec 64)
    (reduction rows row column : Nat) :
    wgmmaOperandByteAddress (tileDescriptor start) .b16 .k row column =
      (tileMap globalBase reduction rows).sharedByte
        (descriptorDecodeBytes start) (row * 16 + column) := by
  have fields : (tileDescriptor start).fields =
      ({ start := start, leading := 1#14, stride := 16#14, base := 0#3,
         mode := 3#2 } : WgmmaDescriptorFields) :=
    wgmma_descriptor_fields_roundtrip _
  unfold wgmmaOperandByteAddress
  simp only [fields, WgmmaDescriptor.leadingBytes, WgmmaDescriptor.strideBytes,
    WgmmaDescriptor.startBytes]
  change wgmmaAddressFromOffset .b32 0#3 (descriptorDecodeBytes start)
      (BitVec.ofNat 64 (wgmmaCanonicalByteOffset .b16 .k .b32 16 256 row column)) =
    (tileMap globalBase reduction rows).sharedByte
      (descriptorDecodeBytes start) (row * 16 + column)
  rw [canonical_tile_offset,wgmma_address_base_zero]
  unfold TensorMap2D.sharedByte tileMap
  congr 2
  congr 1
  change row * 32 + column * 2 = (row * 16 + column) * 2
  omega

private theorem stage_cases (stage : Fin 2) :
    stage = (0 : Fin 2) ∨ stage = (1 : Fin 2) := by
  have h : stage.val = 0 ∨ stage.val = 1 := by omega
  rcases h with h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Fin.ext h)

def aBufferStart (stage : Fin 2) : BitVec 14 := BitVec.ofNat 14 (128 * stage.val)
def bBufferStart (stage : Fin 2) : BitVec 14 := BitVec.ofNat 14 (256 + 16 * stage.val)

theorem a_buffer_start_bytes (stage : Fin 2) :
    descriptorDecodeBytes (aBufferStart stage) = BitVec.ofNat 64 (2048 * stage.val) := by
  rcases stage_cases stage with rfl | rfl <;> decide

theorem b_buffer_start_bytes (stage : Fin 2) :
    descriptorDecodeBytes (bBufferStart stage) =
      BitVec.ofNat 64 (4096 + 256 * stage.val) := by
  rcases stage_cases stage with rfl | rfl <;> decide

theorem buffer_repeating_pattern_aligned (stage : Fin 2) :
    (descriptorDecodeBytes (aBufferStart stage)).toNat % 256 = 0 ∧
    (descriptorDecodeBytes (bBufferStart stage)).toNat % 256 = 0 := by
  rcases stage_cases stage with rfl | rfl <;> decide

#print axioms canonical_tile_offset
#print axioms tma_wgmma_tile_address
#print axioms a_buffer_start_bytes
#print axioms b_buffer_start_bytes
#print axioms buffer_repeating_pattern_aligned
end HopperMatmulParam
