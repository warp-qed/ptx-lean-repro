import Common.Proof.Values.Integer16MaskingRules

namespace PTX.Model.Integer16Correspondence
open MachineState
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- Mathematical embedding of a nominal operand after its signed or
unsigned input normalization. It does not select a machine profile. -/
def extend (signed : Bool) (word : BitVec 16) : BitVec 32 :=
  if signed then word.signExtend 32 else word.setWidth 32

theorem extend_low (signed : Bool) (word : BitVec 16) :
    (extend signed word).setWidth 16=word := by
  cases signed <;> ext index bound <;>
    simp [extend,BitVec.getElem_setWidth,BitVec.getElem_signExtend,
      bound,show index<32 from by omega]

private theorem ofInt64_low32 (value : Int) :
    (BitVec.ofInt 64 value).setWidth 32=BitVec.ofInt 32 value := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth,BitVec.toNat_ofInt]
  omega

private theorem wide32_low32 (signed : Bool) (a b : BitVec 32) :
    (integerWideProduct signed a b).setWidth 32=a*b := by
  cases signed with
  | false=>
    change (BitVec.ofNat 64 (a.toNat*b.toNat)).setWidth 32=a*b
    rw [BitVec.setWidth_ofNat_of_le (show 32≤64 from by decide),
      BitVec.ofNat_mul,BitVec.ofNat_toNat,BitVec.ofNat_toNat]
    simp only [BitVec.setWidth_eq]
  | true=>
    change (BitVec.ofInt 64 (a.toInt*b.toInt)).setWidth 32=a*b
    rw [ofInt64_low32,BitVec.ofInt_mul,BitVec.ofInt_toInt,BitVec.ofInt_toInt]

private theorem canonical_wide_low32 (signed : Bool) (a b : BitVec 16) :
    (integerWideProduct signed (extend signed a) (extend signed b)).setWidth 32 =
      integerWideProduct signed a b := by
  cases signed with
  | false=>
    change (BitVec.ofNat 64 ((a.setWidth 32).toNat*(b.setWidth 32).toNat)).setWidth 32=
      BitVec.ofNat 32 (a.toNat*b.toNat)
    rw [BitVec.toNat_setWidth_of_le (show 16≤32 from by decide),
      BitVec.toNat_setWidth_of_le (show 16≤32 from by decide),
      BitVec.setWidth_ofNat_of_le (show 32≤64 from by decide)]
  | true=>
    change (BitVec.ofInt 64 ((a.signExtend 32).toInt*(b.signExtend 32).toInt)).setWidth 32=
      BitVec.ofInt 32 (a.toInt*b.toInt)
    rw [BitVec.toInt_signExtend_of_le (show 16≤32 from by decide),
      BitVec.toInt_signExtend_of_le (show 16≤32 from by decide),ofInt64_low32]

/-- For normalized inputs, all three product modes have the nominal
PTX16-bit result. Wide returns32bits;high selects bits16..31, rather
than bits32..63 of a promoted32-bit multiplication. -/
theorem canonical_product (part : ProductPart) (signed : Bool)
    (a b : BitVec 16) :
    (product16Retained part signed (extend signed a) (extend signed b)).setWidth
        (productWidth part 16) =
      productBits part signed a b := by
  cases part with
  | low=>
    change ((extend signed a)*(extend signed b)).setWidth 16=a*b
    rw [BitVec.setWidth_mul _ _ (by decide),extend_low,extend_low]
  | wide=>
    change ((extend signed a)*(extend signed b)).setWidth 32=integerWideProduct signed a b
    rw [BitVec.setWidth_eq]
    rw [←wide32_low32 signed (extend signed a) (extend signed b)]
    exact canonical_wide_low32 signed a b
  | high=>
    change ((integerWideProduct signed (extend signed a) (extend signed b)).extractLsb' 16 32).setWidth 16=
      (integerWideProduct signed a b).extractLsb' 16 16
    rw [BitVec.setWidth_extractLsb'_of_le (by decide)]
    have equality:=congrArg (fun word : BitVec 32=>word.extractLsb' 16 16)
      (canonical_wide_low32 signed a b)
    rw [BitVec.extractLsb'_setWidth_of_le (by decide)] at equality
    exact equality

/-- Every represented integer comparison agrees after proper signed or
unsigned input normalization, including equality and inequality. -/
theorem canonical_compare (op : IntegerComparison) (signed : Bool)
    (a b : BitVec 16) :
    integerCompare op signed (extend signed a) (extend signed b)=
      integerCompare op signed a b := by
  have injective : extend signed a=extend signed b ↔ a=b := by
    constructor
    · intro equality
      have low:=congrArg (fun word : BitVec 32=>word.setWidth 16) equality
      simpa only [extend_low] using low
    · intro equality;rw [equality]
  cases op <;> cases signed <;> apply Bool.eq_iff_iff.mpr <;>
    simp_all [integerCompare,extend,BitVec.slt,BitVec.sle,BitVec.ult,BitVec.ule,
      BitVec.toInt_signExtend_of_le (show 16≤32 from by decide),
      BitVec.toNat_setWidth_of_le (show 16≤32 from by decide)]

private theorem retained_shift_amount (left signed : Bool)
    (word count : BitVec 32) :
    integerShift16Retained left signed word count =
      (if left then word <<< min count.toNat 16
       else if signed then word.sshiftRight (min count.toNat 16)
       else word >>> min count.toNat 16) := by
  have countBound : min count.toNat 16<2^32 := by omega
  have clamp : min (min count.toNat 16) 32=min count.toNat 16 := by omega
  simp only [integerShift16Retained,integerShift,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt countBound,clamp]

/-- For normalized inputs, the current retained shift has the nominal
16-bit result for every u32 count. The declared-width16 clamp is explicit;
this theorem does not assert that it exhausts machine-specific choices. -/
theorem canonical_shift (left signed : Bool) (a : BitVec 16) (count : BitVec 32) :
    (integerShift16Retained left signed (extend signed a) count).setWidth 16 =
      integerShift left signed a count := by
  rw [retained_shift_amount]
  unfold integerShift
  have amountBound : min count.toNat 16≤16 := Nat.min_le_right _ _
  cases left with
  | true=>
    change ((extend signed a) <<< min count.toNat 16).setWidth 16=
      a <<< min count.toNat 16
    rw [BitVec.setWidth_shiftLeft_of_le (show 16≤32 from by decide),extend_low]
  | false=>
    cases signed with
    | false=>
      change ((a.setWidth 32) >>> min count.toNat 16).setWidth 16=
        a >>> min count.toNat 16
      have shifted:=BitVec.setWidth_ushiftRight (x:=a) (y:=min count.toNat 16)
        (i:=32) (show 16≤32 from by decide)
      rw [←shifted,BitVec.setWidth_setWidth_of_le _ (show 16≤32 from by decide),
        BitVec.setWidth_eq]
    | true=>
      change ((a.signExtend 32).sshiftRight (min count.toNat 16)).setWidth 16=
        a.sshiftRight (min count.toNat 16)
      apply BitVec.eq_of_getLsbD_eq
      intro index bound
      have index32 : index<32 := by omega
      have shifted32 : min count.toNat 16+index<32 := by omega
      simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_sshiftRight,
        BitVec.getLsbD_signExtend,BitVec.msb_signExtend]
      have not16 : ¬ (16 ≤ index) := by omega
      have not32 : ¬ (32 ≤ index) := by omega
      simp [bound,shifted32,not16,not32]

#print axioms canonical_product
#print axioms canonical_compare
#print axioms canonical_shift
end PTX.Model.Integer16Correspondence
