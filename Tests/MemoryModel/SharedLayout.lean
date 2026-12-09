import Common.PTX.Base.Layouts.WgmmaLayout

namespace PTX.Tests.SharedLayout
open PTX.Model
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/-- PTX §5.5.7's 128-byte swizzle table, with every table cell expanded
into its 16 constituent bytes. row labels and sector labels are in bytes. -/
theorem swizzle128_matches_sector_table :
    ∀ row : Fin 8, ∀ sector : Fin 8, ∀ byte : Fin 16,
      swizzle16 .b128 (BitVec.ofNat 64 (128*row.val + 16*sector.val + byte.val)) =
        BitVec.ofNat 64 (128*row.val + 16*(Nat.xor sector.val row.val) + byte.val) := by
  decide

theorem swizzle64_matches_sector_table :
    ∀ row : Fin 4, ∀ sector : Fin 8, ∀ byte : Fin 16,
      swizzle16 .b64 (BitVec.ofNat 64 (128*row.val + 16*sector.val + byte.val)) =
        BitVec.ofNat 64 (128*row.val + 16*(Nat.xor sector.val row.val) + byte.val) := by
  decide

theorem swizzle32_matches_sector_table :
    ∀ row : Fin 2, ∀ sector : Fin 8, ∀ byte : Fin 16,
      swizzle16 .b32 (BitVec.ofNat 64 (128*row.val + 16*sector.val + byte.val)) =
        BitVec.ofNat 64 (128*row.val + 16*(Nat.xor sector.val row.val) + byte.val) := by
  decide

/-- The nonzero base field must survive construction and decoding. This is
not a claim that swizzled descriptor address interpretation is complete. -/
theorem descriptor_keeps_nonzero_base :
    (WgmmaDescriptor.encode ⟨0x123#14, 0x234#14, 0x345#14, 7#3, 1#2⟩).fields.base = 7#3 := by
  decide

theorem descriptor_mode_one_is_128_bytes :
    (WgmmaDescriptorFields.mk 0#14 0#14 0#14 0#3 1#2).swizzle = .b128 := by
  decide

/-- Official PTX Figure 169 uses tf32, T=4, LBO=64*sizeof(tf32),
SBO=32*sizeof(tf32). This distinguishes descriptor units from element units. -/
theorem figure169_second_k_core_starts_at_256_bytes :
    wgmmaCanonicalByteOffset .b32 .k .none 256 128 0 4 = 256 := by decide

theorem figure169_next_eight_row_group_starts_at_128_bytes :
    wgmmaCanonicalByteOffset .b32 .k .none 256 128 8 0 = 128 := by decide

/-- Figure 172's bf16 MN-major 32B atom has 16 elements along MN;
the next atom uses LBO=128*sizeof(bf16), rather than the K-major rule. -/
theorem figure172_next_mn_atom_uses_256_byte_lbo :
    wgmmaCanonicalByteOffset .b16 .mn .b32 256 512 16 0 = 256 := by decide

theorem figure172_next_k_group_uses_512_byte_sbo :
    wgmmaCanonicalByteOffset .b16 .mn .b32 256 512 0 8 = 512 := by decide


theorem aligned_64_byte_pattern_has_zero_base :
    wgmmaBaseFromPatternStart .b64 512 = some 0#3 := by decide

theorem unaligned_pattern_keeps_nonzero_base :
    wgmmaBaseFromPatternStart .b64 640 = some 5#3 := by decide

end PTX.Tests.SharedLayout
