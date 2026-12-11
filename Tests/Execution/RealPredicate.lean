import Common.Proof.Values.Integer16FrameRules
import Common.Proof.Execution.State.ScalarStateRules

namespace PTX.Model.Tests.RealPredicateExecution
/-- Actual primitive behavior needed for top-1 dispatch, including the tie.
This uses symbolic reals as in the existing model, not IEEE comparison. -/
theorem actual_ge_comparison (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle)
    (dst : Register) (a b : ℝ) :
    s.evalScalar geometry thread profile oracle
      (.compare .ge (.float .f32) dst none (.immediate (.real .f32 a))
        (.immediate (.real .f32 b)) none)=
      .ok (s.advance.write dst (.predicate (decide (b≤a)))) := by
  classical
  simp [MachineState.evalScalar,MachineState.operand,MachineState.real,realCompare,
    combinePredicates,pure,Except.pure,bind,Except.bind]

theorem actual_real_selection (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile) (oracle : Oracle)
    (dst : Register) (a b : ℝ) (predicate : PredicateOperand) (take : Bool)
    (hp : s.predicate predicate=.ok take) :
    s.evalScalar geometry thread profile oracle
      (.select (.float .f32) dst (.immediate (.real .f32 a))
        (.immediate (.real .f32 b)) predicate)=
      .ok (s.advance.write dst (.real .f32 (if take then a else b))) := by
  cases take <;>
    simp [MachineState.evalScalar,MachineState.operand,MachineState.requireMoveType,
      MachineState.moveTypeAccepts,ScalarType.acceptsRegister,ScalarType.accepts,hp,pure,Except.pure,bind,Except.bind]
  all_goals exact MachineState.writeInputValue_of_noninteger16 _ _ _ _ _ _ rfl

#print axioms actual_ge_comparison
#print axioms actual_real_selection
end PTX.Model.Tests.RealPredicateExecution
