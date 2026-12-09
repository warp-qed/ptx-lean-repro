import Common.Proof.Values.Integer16FrameRules

namespace PTX.Model.MachineState

/-- Canonicalization reads the nominal input with its instruction's signed
extension,and is independent of any retained producer precision. -/
theorem integer16ArithmeticWord_masked (state : MachineState) (source : Operand)
    (word : BitVec 16) (signed : Bool) :
    state.integer16ArithmeticWord source (.bits 16 word) signed true=
      .ok (if signed then word.signExtend 32 else word.setWidth 32) := by
  rfl

theorem integer16ArithmeticWord_retained (state : MachineState) (source : Operand)
    (value : Scalar) (signed : Bool) :
    state.integer16ArithmeticWord source value signed false=
      state.integer16Word source value signed := rfl

/-- An output mask cannot change the nominal low16 result. It only changes
the physical backing visible to later promoted instructions. -/
theorem integer16Result_preserves_nominal_low_half (profile : MachineProfile)
    (pc : Nat) (signed : Bool) (word : BitVec 32) :
    (profile.integer16Result pc signed word).setWidth 16=word.setWidth 16 := by
  cases mask : (profile.integer16Execution pc).canonicalArithmeticResult <;>
    cases signed <;> simp [MachineProfile.integer16Result,mask]
  all_goals
    ext index bound
    simp [BitVec.getElem_setWidth,BitVec.getElem_signExtend,bound,
      show index<32 from by omega]

#print axioms integer16ArithmeticWord_masked
#print axioms integer16ArithmeticWord_retained
#print axioms integer16Result_preserves_nominal_low_half
end PTX.Model.MachineState
