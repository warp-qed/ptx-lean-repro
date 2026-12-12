import Common.Proof.Correspondence.Integer16OperationCorrespondence

namespace PTX.Model.Integer16Correspondence
open MachineState
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-- Explicit bit semantics of a promoted shift. The count boundary is a
static datapath choice; the shifted value always has32 physical bits. -/
def promotedShiftBit (physicalCount left signed : Bool)
    (word count : BitVec 32) (index : Fin 32) : Bool :=
  let amount:=min count.toNat (if physicalCount then 32 else 16)
  if left then !(decide (index.val<amount)) && word.getLsbD (index.val-amount)
  else if signed then
    if amount+index.val<32 then word.getLsbD (amount+index.val) else word.msb
  else word.getLsbD (amount+index.val)

/-- Actual promoted execution agrees bit-for-bit with the selected
count boundary,including32 or larger u32 counts and sign fill. -/
theorem promoted_shift_bit (physicalCount left signed : Bool)
    (word count : BitVec 32) (index : Fin 32) :
    (integerShift16Promoted physicalCount left signed word count).getLsbD index.val=
      promotedShiftBit physicalCount left signed word count index := by
  have count16 : min count.toNat 16<2^32:=by omega
  have clamp16 : min (min count.toNat 16) 32=min count.toNat 16:=by omega
  cases physicalCount <;> cases left <;> cases signed <;>
    simp only [integerShift16Promoted,integerShift16Retained,integerShift,promotedShiftBit,
      Bool.false_eq_true,↓reduceIte,BitVec.toNat_ofNat,
      BitVec.getLsbD_shiftLeft,BitVec.getLsbD_ushiftRight,BitVec.getLsbD_sshiftRight,
      index.isLt,Nat.mod_eq_of_lt count16,clamp16,show ¬32 ≤ index.val from by omega,
      decide_true,decide_false,Bool.not_false,Bool.true_and]

theorem promoted_shift_small (physicalCount left signed : Bool) (word count : BitVec 32)
    (small : count.toNat<16) :
    integerShift16Promoted physicalCount left signed word count=
      integerShift16Retained left signed word count := by
  have clamp : min count.toNat 16=count.toNat:=by omega
  cases physicalCount <;>
    simp [integerShift16Promoted,integerShift16Retained,clamp]

/-- Normalized inputs retain the original nominal result for both static
count choices. Arbitrary32-bit producer precision needs the selected rule
above and must not be silently replaced by this normalized-input theorem. -/
theorem canonical_physical_shift (left signed : Bool) (a : BitVec 16) (count : BitVec 32) :
    (integerShift left signed (extend signed a) count).setWidth 16=
      integerShift left signed a count := by
  by_cases small : count.toNat<16
  · have selected:=promoted_shift_small true left signed (extend signed a) count small
    change integerShift left signed (extend signed a) count=
      integerShift16Retained left signed (extend signed a) count at selected
    rw [selected]
    exact canonical_shift left signed a count
  · have clamp16 : min count.toNat 16=16:=by omega
    have enough : 16 ≤ min count.toNat 32:=by omega
    cases left with
    | true=>
      change ((extend signed a) <<< min count.toNat 32).setWidth 16=
        a <<< min count.toNat 16
      rw [BitVec.setWidth_shiftLeft_of_le (show 16 ≤ 32 from by decide),extend_low,
        BitVec.shiftLeft_eq_zero enough,clamp16,BitVec.shiftLeft_eq_zero (by decide)]
    | false=>
      cases signed with
      | false=>
        change ((a.setWidth 32) >>> min count.toNat 32).setWidth 16=
          a >>> min count.toNat 16
        have shifted:=BitVec.setWidth_ushiftRight (x:=a) (y:=min count.toNat 32)
          (i:=32) (show 16 ≤ 32 from by decide)
        rw [←shifted,BitVec.ushiftRight_eq_zero enough,clamp16,
          BitVec.ushiftRight_eq_zero (by decide)]
        rfl
      | true=>
        change ((a.signExtend 32).sshiftRight (min count.toNat 32)).setWidth 16=
          a.sshiftRight (min count.toNat 16)
        rw [clamp16]
        apply BitVec.eq_of_getLsbD_eq
        intro index bound
        have not16 : ¬16 ≤ index:=by omega
        have not32 : ¬32 ≤ index:=by omega
        have after16 : ¬min count.toNat 32+index<16:=by omega
        have last16 : ¬16+index<16:=by omega
        simp only [BitVec.getLsbD_setWidth,BitVec.getLsbD_sshiftRight,
          BitVec.getLsbD_signExtend,BitVec.msb_signExtend]
        by_cases inside : min count.toNat 32+index<32 <;>
          simp [bound,not16,not32,after16,last16,inside]

theorem canonical_promoted_shift (physicalCount left signed : Bool)
    (a : BitVec 16) (count : BitVec 32) :
    (integerShift16Promoted physicalCount left signed (extend signed a) count).setWidth 16=
      integerShift left signed a count := by
  cases physicalCount with
  | false=>exact canonical_shift left signed a count
  | true=>exact canonical_physical_shift left signed a count

#print axioms promoted_shift_bit
#print axioms canonical_promoted_shift
end PTX.Model.Integer16Correspondence
