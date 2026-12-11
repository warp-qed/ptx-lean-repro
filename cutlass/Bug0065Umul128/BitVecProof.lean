import cutlass.Bug0065Umul128.Kernel

namespace Cutlass.Bug0065Umul128

/-- Exact 64-bit computation performed by `fixed.ptx` (`PR #3520`). -/
def fixedUmul128 (a b : Word64) : Word64 × Word64 :=
  let a_lo := a &&& mask32
  let a_hi := a >>> 32
  let b_lo := b &&& mask32
  let b_hi := b >>> 32
  let p_ll := b_lo * a_lo
  let p_lh := b_hi * a_lo
  let p_hl := b_lo * a_hi
  let p_hh := b_hi * a_hi
  let t21 := p_ll >>> 32
  let t22 := p_lh &&& mask32
  let t23 := t21 + t22
  let t24 := p_hl &&& mask32
  let mid := t23 + t24
  let mid_hi := mid <<< 32
  let r_lo := (p_ll &&& mask32) ||| mid_hi
  let r_hi := (((p_lh >>> 32) + p_hh) + (p_hl >>> 32)) + (mid >>> 32)
  (r_lo, r_hi)

/-- Exact 64-bit computation performed by `buggy.ptx` (pre-PR #3520). -/
def buggyUmul128 (a b : Word64) : Word64 × Word64 :=
  let a_lo := a &&& mask32
  let a_hi := a >>> 32
  let b_lo := b &&& mask32
  let b_hi := b >>> 32
  let p_ll := b_lo * a_lo
  let p_lh := b_hi * a_lo
  let p_hl := b_lo * a_hi
  let p_hh := b_hi * a_hi
  let s19 := p_hl + p_lh
  let r20 := p_ll &&& mask32
  let r21 := s19 <<< 32
  let r22 := r21 + p_ll
  let r23 := r22 &&& hiMask32
  let r_lo := r23 ||| r20
  let r25 := p_lh &&& mask32
  let r26 := p_hl &&& mask32
  let r_hi := (r26 + p_hh) + r25
  (r_lo, r_hi)

private theorem bv64_and_mask32_toNat (x : Word64) :
    (x &&& mask32).toNat = x.toNat % 2^32 := by
  have h : mask32 = BitVec.ofNat 64 (2^32 - 1) := rfl
  rw [h]
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by decide : 2^32 - 1 < 2^64)]
  exact Nat.and_two_pow_sub_one_eq_mod x.toNat 32

private theorem bv64_ushr32_toNat (x : Word64) :
    (x >>> 32).toNat = x.toNat / 2^32 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem bv64_shl32_toNat (x : Word64) :
    (x <<< 32).toNat = (x.toNat % 2^32) * 2^32 := by
  have h : (x <<< 32).toNat = (x.toNat * 2^32) % 2^64 := by
    simp [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  rw [h]
  have hpow : 2^64 = 2^32 * 2^32 := by decide
  rw [hpow, Nat.mul_mod_mul_right]

private theorem nat_or_mul_two_pow (a b k : Nat) (ha : a < 2^k) :
    a ||| (b * 2^k) = a + b * 2^k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  by_cases hi : i < k
  · have hpow : 2^k = 2^(k - i) * 2^i := by
      rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hpow2 : 2^(k - i) = 2 * 2^(k - i - 1) := by
      rw [← Nat.pow_succ']
      exact congrArg (2 ^ ·) (by omega)
    have hpos : 0 < 2^i := Nat.pow_pos (by decide)
    have hdiv1 : (b * 2^k) / 2^i = 2 * (b * 2^(k - i - 1)) := by
      rw [hpow, ← Nat.mul_assoc, Nat.mul_div_cancel _ hpos, hpow2]; ring
    have hdiv2 : (a + b * 2^k) / 2^i = a / 2^i + 2 * (b * 2^(k - i - 1)) := by
      rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ hpos, hpow2]; ring
    rw [hdiv1, hdiv2]
    simp only [Nat.one_and_eq_mod_two]
    have h1 : (2 * (b * 2^(k - i - 1))) % 2 = 0 := by omega
    have h2 : (a / 2^i + 2 * (b * 2^(k - i - 1))) % 2 = (a / 2^i) % 2 := by omega
    rw [h1, h2]
    simp
  · have hge : k ≤ i := by omega
    have hpow : 2^i = 2^k * 2^(i - k) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    have hpos : 0 < 2^k := Nat.pow_pos (by decide)
    have ha0 : a / 2^i = 0 :=
      Nat.div_eq_of_lt (Nat.lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hge))
    have hdiv1 : (b * 2^k) / 2^i = b / 2^(i - k) := by
      rw [hpow, Nat.mul_comm b (2^k), Nat.mul_div_mul_left _ _ hpos]
    have hdiv2 : (a + b * 2^k) / 2^i = b / 2^(i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [ha0, hdiv1, hdiv2]
    simp

private theorem bv64_or_disjoint_toNat (x y : Word64) (hx : x.toNat < 2^32) :
    (x ||| (y <<< 32)).toNat = x.toNat + (y.toNat % 2^32) * 2^32 := by
  rw [BitVec.toNat_or, bv64_shl32_toNat]
  exact nat_or_mul_two_pow x.toNat (y.toNat % 2^32) 32 hx

/-- Universal 128-bit correctness of `fixed.ptx` across all `2^128` pairs `(a, b)`.
Notably, the carry sum `r_hi` attains the exact 64-bit maximum `2^64 - 1` when
`a = b = 2^64 - 1`, requiring tight overflow bounds without slack. -/
theorem fixedUmul128_spec (a b : Word64) :
    (fixedUmul128 a b).2.toNat * 2^64 + (fixedUmul128 a b).1.toNat = a.toNat * b.toNat := by
  dsimp only [fixedUmul128]
  set al := a.toNat % 2^32
  set ah := a.toNat / 2^32
  set bl := b.toNat % 2^32
  set bh := b.toNat / 2^32
  have ha_lt : a.toNat < 2^64 := a.isLt
  have hb_lt : b.toNat < 2^64 := b.isLt
  have hal : al < 2^32 := Nat.mod_lt _ (by decide)
  have hbl : bl < 2^32 := Nat.mod_lt _ (by decide)
  have hah : ah < 2^32 := by omega
  have hbh : bh < 2^32 := by omega
  have ha_eq : a.toNat = ah * 2^32 + al := by omega
  have hb_eq : b.toNat = bh * 2^32 + bl := by omega
  have h_alo : (a &&& mask32).toNat = al := bv64_and_mask32_toNat a
  have h_ahi : (a >>> 32).toNat = ah := bv64_ushr32_toNat a
  have h_blo : (b &&& mask32).toNat = bl := bv64_and_mask32_toNat b
  have h_bhi : (b >>> 32).toNat = bh := bv64_ushr32_toNat b
  have h_mul_lt : ∀ x y : Nat, x < 2^32 → y < 2^32 → x * y < 2^64 := by
    intro x y hx hy
    have h1 : x ≤ 2^32 - 1 := by omega
    have h2 : y ≤ 2^32 - 1 := by omega
    have h3 : x * y ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul h1 h2
    omega
  have h_pll : ((b &&& mask32) * (a &&& mask32)).toNat = bl * al := by
    rw [BitVec.toNat_mul, h_blo, h_alo, Nat.mod_eq_of_lt (h_mul_lt bl al hbl hal)]
  have h_plh : ((b >>> 32) * (a &&& mask32)).toNat = bh * al := by
    rw [BitVec.toNat_mul, h_bhi, h_alo, Nat.mod_eq_of_lt (h_mul_lt bh al hbh hal)]
  have h_phl : ((b &&& mask32) * (a >>> 32)).toNat = bl * ah := by
    rw [BitVec.toNat_mul, h_blo, h_ahi, Nat.mod_eq_of_lt (h_mul_lt bl ah hbl hah)]
  have h_phh : ((b >>> 32) * (a >>> 32)).toNat = bh * ah := by
    rw [BitVec.toNat_mul, h_bhi, h_ahi, Nat.mod_eq_of_lt (h_mul_lt bh ah hbh hah)]
  set pll := bl * al
  set plh := bh * al
  set phl := bl * ah
  set phh := bh * ah
  have hpll_lt : pll < 2^64 := h_mul_lt bl al hbl hal
  have hplh_lt : plh < 2^64 := h_mul_lt bh al hbh hal
  have hphl_lt : phl < 2^64 := h_mul_lt bl ah hbl hah
  have hphh_lt : phh ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have h_t21 : (((b &&& mask32) * (a &&& mask32)) >>> 32).toNat = pll / 2^32 := by
    rw [bv64_ushr32_toNat, h_pll]
  have h_t22 : (((b >>> 32) * (a &&& mask32)) &&& mask32).toNat = plh % 2^32 := by
    rw [bv64_and_mask32_toNat, h_plh]
  have h_t24 : (((b &&& mask32) * (a >>> 32)) &&& mask32).toNat = phl % 2^32 := by
    rw [bv64_and_mask32_toNat, h_phl]
  have h_t23 : ((((b &&& mask32) * (a &&& mask32)) >>> 32) +
      (((b >>> 32) * (a &&& mask32)) &&& mask32)).toNat = pll / 2^32 + plh % 2^32 := by
    rw [BitVec.toNat_add, h_t21, h_t22]
    have h1 : pll / 2^32 < 2^32 := by omega
    have h2 : plh % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
    exact Nat.mod_eq_of_lt (by omega)
  have h_mid : (((((b &&& mask32) * (a &&& mask32)) >>> 32) +
      (((b >>> 32) * (a &&& mask32)) &&& mask32)) +
      (((b &&& mask32) * (a >>> 32)) &&& mask32)).toNat =
      pll / 2^32 + plh % 2^32 + phl % 2^32 := by
    rw [BitVec.toNat_add, h_t23, h_t24]
    have h1 : pll / 2^32 < 2^32 := by omega
    have h2 : plh % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
    have h3 : phl % 2^32 < 2^32 := Nat.mod_lt _ (by decide)
    exact Nat.mod_eq_of_lt (by omega)
  set midNat := pll / 2^32 + plh % 2^32 + phl % 2^32
  have h_rlo : ((((b &&& mask32) * (a &&& mask32)) &&& mask32) |||
      ((((((b &&& mask32) * (a &&& mask32)) >>> 32) +
        (((b >>> 32) * (a &&& mask32)) &&& mask32)) +
        (((b &&& mask32) * (a >>> 32)) &&& mask32)) <<< 32)).toNat =
      pll % 2^32 + (midNat % 2^32) * 2^32 := by
    have hlt : (((b &&& mask32) * (a &&& mask32)) &&& mask32).toNat < 2^32 := by
      rw [bv64_and_mask32_toNat, h_pll]; exact Nat.mod_lt _ (by decide)
    rw [bv64_or_disjoint_toNat _ _ hlt, bv64_and_mask32_toNat, h_pll, h_mid]
  -- Tight upper bounds for r_hi (exact tightness at a = b = 2^64 - 1: r_hi = 2^64 - 1)
  have hplh_hi : plh / 2^32 ≤ 2^32 - 2 := by
    have : plh ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hphl_hi : phl / 2^32 ≤ 2^32 - 2 := by
    have : phl ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hpll_hi : pll / 2^32 ≤ 2^32 - 2 := by
    have : pll ≤ (2^32 - 1) * (2^32 - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hmid_hi : midNat / 2^32 ≤ 2 := by
    have : plh % 2^32 ≤ 2^32 - 1 := by omega
    have : phl % 2^32 ≤ 2^32 - 1 := by omega
    omega
  have h_rhi_lt : plh / 2^32 + phh + phl / 2^32 + midNat / 2^32 < 2^64 := by omega
  have h_rhi : (((((b >>> 32) * (a &&& mask32)) >>> 32) +
      ((b >>> 32) * (a >>> 32))) +
      (((b &&& mask32) * (a >>> 32)) >>> 32) +
      ((((((b &&& mask32) * (a &&& mask32)) >>> 32) +
        (((b >>> 32) * (a &&& mask32)) &&& mask32)) +
        (((b &&& mask32) * (a >>> 32)) &&& mask32)) >>> 32)).toNat =
      plh / 2^32 + phh + phl / 2^32 + midNat / 2^32 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      bv64_ushr32_toNat, bv64_ushr32_toNat, bv64_ushr32_toNat,
      h_plh, h_phh, h_phl, h_mid]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [h_rlo, h_rhi, ha_eq, hb_eq]
  have hdiv_pll : pll = (pll / 2^32) * 2^32 + pll % 2^32 := by omega
  have hdiv_plh : plh = (plh / 2^32) * 2^32 + plh % 2^32 := by omega
  have hdiv_phl : phl = (phl / 2^32) * 2^32 + phl % 2^32 := by omega
  have hdiv_mid : midNat = (midNat / 2^32) * 2^32 + midNat % 2^32 := by omega
  have hprod : (ah * 2^32 + al) * (bh * 2^32 + bl) =
      phh * 2^64 + (plh + phl) * 2^32 + pll := by
    simp only [phh, plh, phl, pll]
    ring
  rw [hprod]
  omega

/-- Concrete counterexample from upstream PR #3520 / Issue #3492:
`0xffffffff * 0x100000000` yields `r_hi = 0xffffffff` instead of `0`. -/
def counterA : Word64 := BitVec.ofNat 64 0xffffffff
def counterB : Word64 := BitVec.ofNat 64 0x100000000

theorem buggyUmul128_counterexample :
    (buggyUmul128 counterA counterB).2.toNat * 2^64 + (buggyUmul128 counterA counterB).1.toNat ≠
      counterA.toNat * counterB.toNat := by
  decide

#print axioms fixedUmul128_spec
#print axioms buggyUmul128_counterexample

end Cutlass.Bug0065Umul128
