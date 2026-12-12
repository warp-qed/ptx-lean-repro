import cutlass.PR3531ABitAndReduce.Kernel

namespace Cutlass.PR3531ABitAndReduce
open PTX.Model

/-! Pure-axiom bit-to-byte correspondence proofs for `PR-3531-a` (no `bv_decide`). -/

/-- PTX `nvcc` tail mask `~((-1u) << r)` for `1 ≤ r < 8`. -/
def tailMask32 (r : Nat) : Word32 :=
  ~~~(BitVec.ofNat 32 4294967295 <<< (BitVec.ofNat 32 r).toNat)

theorem u8_setWidth16_signExtend32 (b : Byte8) :
    (b.setWidth 16).signExtend 32 = b.setWidth 32 := by
  apply BitVec.eq_of_toNat_eq
  have hb : b.toNat < 256 := b.isLt
  have h16 : (b.setWidth 16).toNat = b.toNat := by
    simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have h32 : (b.setWidth 32).toNat = b.toNat := by
    simp only [BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt (by omega)
  have hmsb : (b.setWidth 16).msb = false := by
    rw [BitVec.msb_eq_decide, decide_eq_false_iff_not]
    omega
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hmsb]
  simp only [BitVec.toNat_setWidth, h16, h32]
  exact Nat.mod_eq_of_lt (by omega)

theorem u8_setWidth16_eq_255_iff (b : Byte8) :
    (b.setWidth 16 == BitVec.ofNat 16 255) = (b == 255#8) := by
  have hb : b.toNat < 256 := b.isLt
  by_cases h : b.toNat = 255
  · have hb1 : b = 255#8 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst hb1; decide
  · have hb1 : b ≠ 255#8 := fun heq => h (by simpa using congrArg BitVec.toNat heq)
    have hb2 : b.setWidth 16 ≠ BitVec.ofNat 16 255 := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      exact h h1
    simp [hb1, hb2]

theorem u8_setWidth32_eq_255_iff (b : Byte8) :
    (b.setWidth 32 == BitVec.ofNat 32 255) = (b == 255#8) := by
  have hb : b.toNat < 256 := b.isLt
  by_cases h : b.toNat = 255
  · have hb1 : b = 255#8 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst hb1; decide
  · have hb1 : b ≠ 255#8 := fun heq => h (by simpa using congrArg BitVec.toNat heq)
    have hb2 : b.setWidth 32 ≠ BitVec.ofNat 32 255 := by
      intro heq
      have h1 := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat] at h1
      rw [Nat.mod_eq_of_lt (by omega)] at h1
      exact h h1
    simp [hb1, hb2]

private theorem all_bits_255 : ∀ j : Fin 8, (255#8).getLsbD j.val = true := by decide

theorem byte_eq_255_iff_all_bits (b : Byte8) :
    b = 255#8 ↔ ∀ j : Nat, j < 8 → b.getLsbD j = true := by
  constructor
  · intro h j hj
    subst h
    exact all_bits_255 ⟨j, hj⟩
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [h i hi, all_bits_255 ⟨i, hi⟩]

private theorem tailMask32_getLsbD_fin :
    ∀ (r : Fin 8) (i : Fin 32), 1 ≤ r.val →
      (tailMask32 r.val).getLsbD i.val = decide (i.val < r.val) := by decide

theorem tailMask32_getLsbD (r : Nat) (hr1 : 1 ≤ r) (hr8 : r < 8) (i : Nat) (hi : i < 32) :
    (tailMask32 r).getLsbD i = decide (i < r) :=
  tailMask32_getLsbD_fin ⟨r, hr8⟩ ⟨i, hi⟩ hr1

theorem tailMask32_eq_iff_low_bits (b : Byte8) (r : Nat) (hr1 : 1 ≤ r) (hr8 : r < 8) :
    (b.setWidth 32 &&& tailMask32 r = tailMask32 r) ↔
      ∀ j : Nat, j < r → b.getLsbD j = true := by
  constructor
  · intro heq j hj
    have hbit := congrArg (fun x => x.getLsbD j) heq
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth] at hbit
    have hm := tailMask32_getLsbD r hr1 hr8 j (by omega)
    rw [hm] at hbit
    simp only [show decide (j < r) = true from decide_eq_true hj, Bool.and_true,
      show decide (j < 32) = true from decide_eq_true (by omega), Bool.true_and] at hbit
    exact hbit
  · intro hbits
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_setWidth]
    rw [tailMask32_getLsbD r hr1 hr8 i hi]
    by_cases hir : i < r
    · simp [hir, show i < 32 by omega, hbits i hir]
    · simp [hir]

theorem bitAnd_mod8 (n : Nat) (hn : n < 2^32) :
    (BitVec.ofNat 32 n &&& BitVec.ofNat 32 7) = BitVec.ofNat 32 (n % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  have h1 : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have h2 : (BitVec.ofNat 32 7).toNat = 7 := by decide
  have h3 : (BitVec.ofNat 32 (n % 8)).toNat = n % 8 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, h3]
  have h7 : (7 : Nat) = 2^3 - 1 := rfl
  rw [h7, Nat.and_two_pow_sub_one_eq_mod]

theorem shr_div8 (n : Nat) (hn : n < 2^32) :
    BitVec.ushiftRight (BitVec.ofNat 32 n) 3 = BitVec.ofNat 32 (n / 8) := by
  apply BitVec.eq_of_toNat_eq
  change ((BitVec.ofNat 32 n) >>> 3).toNat = (BitVec.ofNat 32 (n / 8)).toNat
  rw [BitVec.toNat_ushiftRight]
  have h1 : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hn
  have h2 : (BitVec.ofNat 32 (n / 8)).toNat = n / 8 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [h1, h2, Nat.shiftRight_eq_div_pow]

/-- Loop boolean accumulator over the first `k` full bytes (`0..k-1`). -/
def fullBytesAllOnes (data : Nat → Byte8) : Nat → Bool
  | 0 => true
  | k + 1 => fullBytesAllOnes data k && (data k == 255#8)

theorem fullBytesAllOnes_eq_true_iff (data : Nat → Byte8) (k : Nat) :
    fullBytesAllOnes data k = true ↔ ∀ b, b < k → data b = 255#8 := by
  induction k with
  | zero =>
    simp [fullBytesAllOnes]
  | succ k ih =>
    simp only [fullBytesAllOnes, Bool.and_eq_true, beq_iff_eq, ih]
    constructor
    · rintro ⟨hprev, hlast⟩ b hb
      by_cases hbk : b < k
      · exact hprev b hbk
      · have : b = k := by omega
        subst this; exact hlast
    · intro hall
      exact ⟨fun b hb => hall b (by omega), hall k (by omega)⟩

theorem allBitsSet_iff_full_and_tail (N : Nat) (data : Nat → Byte8) :
    allBitsSet N data = true ↔
      fullBytesAllOnes data (N / 8) = true ∧
      (N % 8 ≠ 0 → ∀ j, j < N % 8 → (data (N / 8)).getLsbD j = true) := by
  rw [allBitsSet, decide_eq_true_eq, fullBytesAllOnes_eq_true_iff]
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · intro b hb
      rw [byte_eq_255_iff_all_bits]
      intro j hj
      have hi : b * 8 + j < N := by omega
      have h := hall ⟨b * 8 + j, hi⟩
      have hq : (b * 8 + j) / 8 = b := by omega
      have hr : (b * 8 + j) % 8 = j := by omega
      simpa [hq, hr] using h
    · intro _ j hj
      have hi : (N / 8) * 8 + j < N := by omega
      have h := hall ⟨(N / 8) * 8 + j, hi⟩
      have hq : ((N / 8) * 8 + j) / 8 = N / 8 := by omega
      have hr : ((N / 8) * 8 + j) % 8 = j := by omega
      simpa [hq, hr] using h
  · rintro ⟨hfull, htail⟩ ⟨i, hi⟩
    by_cases hq : i / 8 < N / 8
    · have hb := hfull (i / 8) hq
      exact (byte_eq_255_iff_all_bits (data (i / 8))).mp hb (i % 8) (Nat.mod_lt i (by decide))
    · have heq : i / 8 = N / 8 := by omega
      have hrem : N % 8 ≠ 0 := by omega
      have hlt : i % 8 < N % 8 := by omega
      rw [heq]
      exact htail hrem (i % 8) hlt

end Cutlass.PR3531ABitAndReduce
