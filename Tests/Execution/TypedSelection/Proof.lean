import Frontend.Module
import Common.Proof.Values.Integer16FrameRules
import Tests.Execution.TypedSelection.Source
namespace PTX.Model.Tests.TypedSelection
open MachineState
/-- Floating selection copies either raw word without numeric interpretation. -/
theorem actual_selection_preserves_words (state : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) (format : FloatFormat)
    (a b : BitVec (8*format.bytes)) (predicate : PredicateOperand) (take : Bool)
    (first : state.registers 0=some (.bits (8*format.bytes) a))
    (second : state.registers 1=some (.bits (8*format.bytes) b))
    (chosen : state.predicate predicate=.ok take) :
    state.evalScalar geometry thread profile oracle
      (.select (.float format) 3 (.register 0) (.register 1) predicate)=
      .ok (state.advance.write 3 (.bits (8*format.bytes) (if take then a else b))) := by
  cases take <;>
    simp [evalScalar,operand,first,second,chosen,requireMoveType,moveTypeAccepts,
      ScalarType.acceptsRegister,pure,Except.pure,bind,Except.bind]
  all_goals exact writeInputValue_of_noninteger16 _ _ _ _ _ _ rfl
/-- A bit-sized conditional copy retains a symbolic f32 value. -/
theorem actual_word_selection_keeps_symbolic_real (state : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (oracle : Oracle) (a b : ℝ)
    (predicate : PredicateOperand) (take : Bool)
    (first : state.registers 0=some (.real .f32 a))
    (second : state.registers 1=some (.real .f32 b))
    (chosen : state.predicate predicate=.ok take) :
    state.evalScalar geometry thread profile oracle
      (.select (.raw .w32) 3 (.register 0) (.register 1) predicate)=
      .ok (state.advance.write 3 (.real .f32 (if take then a else b))) := by
  cases take <;>
    simp [evalScalar,operand,first,second,chosen,requireMoveType,moveTypeAccepts,
      IntegerWidth.bytes,IntegerWidth.bits,FloatFormat.bytes,
      pure,Except.pure,bind,Except.bind]
  all_goals exact writeInputValue_of_noninteger16 _ _ _ _ _ _ rfl
noncomputable def sourceResult (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) : Source.M MachineState := do
  let checked←Source.decodeSingleEntryModule PTX.Tests.TypedSelectionSource.module []
  pure (MachineState.run checked.program geometry thread profile environment oracle 6)
theorem source_reaches_exit (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle) :
    (sourceResult geometry thread profile environment oracle).map MachineState.status=
      .ok .exited := rfl
theorem source_keeps_both_selected_words (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) :
    (sourceResult geometry thread profile environment oracle).map (fun state=>
      [state.registers 2,state.registers 3])=
      .ok [some (.bits 32 1),some (.bits 32 0)] := rfl
theorem source_uses_no_oracle (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment) (oracle : Oracle) :
    (sourceResult geometry thread profile environment oracle).map MachineState.query=.ok 0 := rfl
#print axioms actual_selection_preserves_words
#print axioms actual_word_selection_keeps_symbolic_real
#print axioms source_reaches_exit
#print axioms source_keeps_both_selected_words
#print axioms source_uses_no_oracle
end PTX.Model.Tests.TypedSelection
