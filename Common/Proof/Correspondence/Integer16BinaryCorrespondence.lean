import Common.Proof.Correspondence.Integer16OperationCorrespondence

namespace PTX.Model.Integer16Correspondence
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem ofInt32_low16 (value : Int) :
    (BitVec.ofInt 32 value).setWidth 16 = BitVec.ofInt 16 value := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  omega

private theorem sdiv_integer {width : Nat} (a b : BitVec width) :
    a.sdiv b = BitVec.ofInt width (a.toInt.tdiv b.toInt) := by
  apply BitVec.toInt_inj.mp
  rw [BitVec.toInt_sdiv, BitVec.toInt_ofInt]

private theorem srem_integer {width : Nat} (a b : BitVec width) :
    a.srem b = BitVec.ofInt width (a.toInt.tmod b.toInt) := by
  have encoded : BitVec.ofInt width (a.srem b).toInt = a.srem b := BitVec.ofInt_toInt
  rw [←encoded, BitVec.toInt_srem]

theorem canonical_unsigned_div (a b : BitVec 16) :
    ((extend false a).udiv (extend false b)).setWidth 16 = a.udiv b := by
  apply BitVec.eq_of_toNat_eq
  change (((a.setWidth 32).toNat / (b.setWidth 32).toNat) % 2^16) = a.toNat / b.toNat
  rw [BitVec.toNat_setWidth_of_le (show 16 ≤ 32 from by decide),
    BitVec.toNat_setWidth_of_le (show 16 ≤ 32 from by decide)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) a.isLt)

theorem canonical_unsigned_rem (a b : BitVec 16) :
    ((extend false a).umod (extend false b)).setWidth 16 = a.umod b := by
  apply BitVec.eq_of_toNat_eq
  change (((a.setWidth 32).toNat % (b.setWidth 32).toNat) % 2^16) = a.toNat % b.toNat
  rw [BitVec.toNat_setWidth_of_le (show 16 ≤ 32 from by decide),
    BitVec.toNat_setWidth_of_le (show 16 ≤ 32 from by decide)]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le _ _) a.isLt)

/-- Both original machine rounding choices are preserved, including the
nominal signed-overflow wrap. No nonzero denominator premise is needed here. -/
theorem canonical_signed_quotient (profile : MachineProfile) (a b : BitVec 16) :
    (signedQuotient profile (extend true a) (extend true b)).setWidth 16 =
      signedQuotient profile a b := by
  cases choice : profile.signedDivisionRounding <;>
    simp only [signedQuotient, choice, extend, ite_true, sdiv_integer,
      BitVec.toInt_signExtend_of_le (show 16 ≤ 32 from by decide), ofInt32_low16]

theorem canonical_signed_remainder (profile : MachineProfile) (a b : BitVec 16) :
    (signedRemainder profile (extend true a) (extend true b)).setWidth 16 =
      signedRemainder profile a b := by
  cases choice : profile.signedDivisionRounding <;>
    simp only [signedRemainder, choice, extend, ite_true, srem_integer,
      BitVec.toInt_signExtend_of_le (show 16 ≤ 32 from by decide), ofInt32_low16]

/-- Restriction of a promoted arithmetic outcome to its declared16-bit
word. Unspecified outcomes stay unspecified; no result is picked for them. -/
def lowOutcome : IntegerOutcome 32 → IntegerOutcome 16
  | .value word => .value (word.setWidth 16)
  | .unspecified => .unspecified

private theorem extend_zero_iff (signed : Bool) (word : BitVec 16) :
    extend signed word = 0 ↔ word = 0 := by
  constructor
  · intro zero
    have low := congrArg (fun value : BitVec 32 => value.setWidth 16) zero
    rw [extend_low] at low
    exact low
  · rintro rfl
    cases signed <;> simp [extend]

/-- All10 represented binary operations agree after signed/unsigned input
normalization and low-half output projection. Division/rem by zero remain
unspecified on BOTH sides, rather than imposing a fixed Oracle value. -/
theorem canonical_binary_outcome (profile : MachineProfile) (op : IntegerBinary)
    (signed : Bool) (a b : BitVec 16) :
    lowOutcome (integerBinary profile op signed (extend signed a) (extend signed b)) =
      integerBinary profile op signed a b := by
  cases op with
  | add => simp [integerBinary, lowOutcome, BitVec.setWidth_add, extend_low]
  | sub =>
      simp only [integerBinary, lowOutcome]
      congr 1
      rw [BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ (show 16 ≤ 32 from by decide),
        BitVec.setWidth_neg_of_le (show 16 ≤ 32 from by decide), extend_low, extend_low]
      exact (BitVec.sub_eq_add_neg a b).symm
  | mulLow =>
      simp only [integerBinary, lowOutcome]
      congr 1
      rw [BitVec.setWidth_mul _ _ (show 16 ≤ 32 from by decide), extend_low, extend_low]
  | bitAnd => simp [integerBinary, lowOutcome, extend_low]
  | bitOr => simp [integerBinary, lowOutcome, extend_low]
  | bitXor => simp [integerBinary, lowOutcome, extend_low]
  | min | max =>
      cases signed <;>
        simp only [integerBinary, Bool.false_eq_true, ite_false, ite_true, extend,
          BitVec.toInt_signExtend_of_le (show 16 ≤ 32 from by decide),
          BitVec.toNat_setWidth_of_le (show 16 ≤ 32 from by decide)]
      all_goals
        split <;> simp only [lowOutcome, IntegerOutcome.value.injEq]
        all_goals first | exact extend_low true _ | exact extend_low false _
  | div | rem =>
      by_cases zero : b = 0
      · simp only [integerBinary, extend_zero_iff, zero, ite_true, lowOutcome]
      · cases signed <;>
          simp only [integerBinary, extend_zero_iff, zero, ite_false, lowOutcome,
            Bool.false_eq_true, ite_false, ite_true, canonical_unsigned_div, canonical_unsigned_rem,
            canonical_signed_quotient, canonical_signed_remainder]

/-- Any actual promoted answer has an allowed nominal low word, including
arbitrary answers to unspecified division/rem. -/
theorem canonical_binary_allows (profile : MachineProfile) (op : IntegerBinary)
    (signed : Bool) (a b : BitVec 16) (answer : BitVec 32)
    (allowed : (integerBinary profile op signed (extend signed a) (extend signed b)).Allows answer) :
    (integerBinary profile op signed a b).Allows (answer.setWidth 16) := by
  rw [←canonical_binary_outcome profile op signed a b]
  cases actual : integerBinary profile op signed (extend signed a) (extend signed b) with
  | value expected =>
      simp only [actual, IntegerOutcome.Allows] at allowed
      simpa only [lowOutcome, IntegerOutcome.Allows] using congrArg (fun word : BitVec 32 => word.setWidth 16) allowed
  | unspecified => trivial

/-- Negation, absolute value and bitwise not also preserve the declared
low word after their proper signed/unsigned input normalization. -/
theorem canonical_unary (op : IntegerUnary) (a : BitVec 16) :
    (integerUnary op (extend (op != .bitNot) a)).setWidth 16 = integerUnary op a := by
  cases op with
  | neg =>
      change (-(a.signExtend 32)).setWidth 16 = -a
      rw [BitVec.setWidth_neg_of_le (show 16 ≤ 32 from by decide)]
      exact congrArg Neg.neg (extend_low true a)
  | abs =>
      change ((a.signExtend 32).abs).setWidth 16 = a.abs
      have sameSign : (a.signExtend 32).msb = a.msb := by simp [BitVec.msb_signExtend]
      by_cases negative : a.msb = true
      · simp only [BitVec.abs, sameSign, negative, ite_true]
        change (-(a.signExtend 32)).setWidth 16 = -a
        rw [BitVec.setWidth_neg_of_le (show 16 ≤ 32 from by decide)]
        exact congrArg Neg.neg (extend_low true a)
      · simp only [BitVec.abs, sameSign, negative, ite_false]
        exact extend_low true a
  | bitNot =>
      ext index bound
      simp [integerUnary, extend, BitVec.getElem_setWidth,
        BitVec.getElem_not, bound, show index < 32 from by omega]

#print axioms canonical_unsigned_div
#print axioms canonical_unsigned_rem
#print axioms canonical_signed_quotient
#print axioms canonical_signed_remainder
#print axioms canonical_binary_outcome
#print axioms canonical_unary
#print axioms canonical_binary_allows
end PTX.Model.Integer16Correspondence
