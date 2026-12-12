import Common.Proof.Correspondence.Integer16BinaryCorrespondence

namespace PTX.Model.MachineState
open Integer16Correspondence
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

private theorem binary_bind_success {α β : Type} (input : Except MachineFault α)
    (action : α → Except MachineFault β) (value : β)
    (success : (input >>= action) = .ok value) :
    ∃ result, input = .ok result ∧ action result = .ok value := by
  cases input with
  | error fault => cases success
  | ok result => exact ⟨result, rfl, success⟩

/-- A chosen integer answer satisfies the represented allowed-outcome set.
In particular unspecified division/rem consume one actual typed Oracle query,
but their value is never fixed by this lemma. -/
theorem chooseInteger_allows_and_query (state result : MachineState) (oracle : Oracle)
    {width : Nat} (outcome : IntegerOutcome width) (word : BitVec width)
    (success : state.chooseInteger oracle outcome = .ok (word, result)) :
    outcome.Allows word ∧ result.query = state.query +
      (match outcome with | .value _ => 0 | .unspecified => 1) := by
  cases outcome with
  | value expected =>
      simp only [chooseInteger, Except.ok.injEq, Prod.mk.injEq] at success
      obtain ⟨same, stateSame⟩ := success
      subst word; subst result
      exact ⟨rfl, by simp⟩
  | unspecified =>
      cases choice : (readOracle oracle state.query >>= bits width) with
      | error fault => simp only [chooseInteger, choice, reduceCtorEq] at success
      | ok answer =>
          simp only [chooseInteger, choice, Except.ok.injEq, Prod.mk.injEq] at success
          obtain ⟨_, stateSame⟩ := success
          subst result
          exact ⟨True.intro, rfl⟩

/-- All10 binary forms through the actual promoted evalScalar branch.
The profile's two input masks are the explicit comparison scope, not a new
Kernel Pre. Producer backing and output-mask policy remain arbitrary.
The nominal result is Allowed, so division/rem by zero remain unconstrained. -/
theorem evalScalar_canonical16_binary
    (state result : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle)
    (op : IntegerBinary) (signed : Bool) (dst : Register) (first second : Operand)
    (a b : BitVec 16)
    (promoted : profile.retainInteger16 state.pc = true)
    (input0 : profile.maskInteger16Input state.pc 0 = true)
    (input1 : profile.maskInteger16Input state.pc 1 = true)
    (read0 : state.operand geometry thread first = .ok (.bits 16 a))
    (read1 : state.operand geometry thread second = .ok (.bits 16 b))
    (success : state.evalScalar geometry thread profile oracle
      (.integerBinary op signed .w16 dst first second) = .ok result) :
    ∃ answer : BitVec 16,
      result.registers dst = some (.bits 16 answer) ∧
      (integerBinary profile op signed a b).Allows answer := by
  have actual :
      (state.advance.chooseInteger oracle
          (integerBinary profile op signed (extend signed a) (extend signed b)) >>= fun chosen =>
        pure (chosen.2.writeInteger16 dst (profile.integer16Result state.pc signed chosen.1))) =
      .ok result := by
    simpa [evalScalar, promoted, input0, input1, read0, read1,
      integer16ArithmeticWord, extend, bits, bind, Except.bind, pure, Except.pure,
      Bool.and_self, ite_true, beq_self_eq_true, Bool.true_eq] using success
  obtain ⟨⟨word, chosenState⟩, choice, finish⟩ := binary_bind_success _ _ _ actual
  have allowed := (chooseInteger_allows_and_query state.advance chosenState oracle _ word choice).1
  have nominal := canonical_binary_allows profile op signed a b word allowed
  simp only [pure, Except.pure, Except.ok.injEq] at finish
  subst result
  refine ⟨word.setWidth 16, ?_, nominal⟩
  simp only [writeInteger16, write, put, ite_true]
  rw [integer16Result_preserves_nominal_low_half]

/-- Actual unary execution preserves the nominal neg/abs/not result after
its one input mask. The physical backing and output-mask choice stay free. -/
theorem evalScalar_canonical16_unary
    (state result : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle)
    (op : IntegerUnary) (dst : Register) (source : Operand) (a : BitVec 16)
    (promoted : profile.retainInteger16 state.pc = true)
    (input0 : profile.maskInteger16Input state.pc 0 = true)
    (read : state.operand geometry thread source = .ok (.bits 16 a))
    (success : state.evalScalar geometry thread profile oracle
      (.integerUnary op .w16 dst source) = .ok result) :
    result.registers dst = some (.bits 16 (integerUnary op a)) := by
  simp [evalScalar, promoted, input0, read, integer16ArithmeticWord,
    bits, bind, Except.bind, pure, Except.pure] at success
  rw [←success]
  simp only [writeInteger16, write, put, ite_true]
  rw [integer16Result_preserves_nominal_low_half]
  simpa [extend] using congrArg (fun word : BitVec 16 => some (Scalar.bits 16 word)) (canonical_unary op a)

#print axioms chooseInteger_allows_and_query
#print axioms evalScalar_canonical16_binary
#print axioms evalScalar_canonical16_unary
end PTX.Model.MachineState
