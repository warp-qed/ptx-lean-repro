import Frontend.Module
import Tests.Execution.OpaqueWordMove.Source

namespace PTX.Model.Tests.OpaqueWordMove
open MachineState

theorem width_matched_real_copy (width : IntegerWidth) (format : FloatFormat)
    (value : ℝ) (sameWidth : width.bytes=format.bytes) :
    requireMoveType (.raw width) (.real format value)=.ok (.real format value) := by
  simp [requireMoveType,moveTypeAccepts,sameWidth]

theorem scalar_word_move_copies_actual_register (state : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry) (profile : MachineProfile)
    (oracle : Oracle) (width : IntegerWidth) (format : FloatFormat) (value : ℝ)
    (source destination : Register) (sameWidth : width.bytes=format.bytes)
    (present : state.registers source=some (.real format value)) :
    state.evalScalar geometry thread profile oracle
      (.move (.raw width) destination (.register source)) =
      .ok (state.advance.writeMemoryValue (.raw width) destination (.real format value)) := by
  cases width <;>
    simp [evalScalar,readMoveOperand,operand,present,requireMoveType,moveTypeAccepts,
      sameWidth,writeInputValue,integer16Type,bind,pure,Except.bind,Except.pure]

theorem word32_matches_shuffle_word (value : Scalar) :
    moveTypeAccepts (.raw .w32) value ↔ shuffleWord value := by
  cases value with
  | predicate value => simp [moveTypeAccepts,ScalarType.acceptsRegister,ScalarType.accepts,shuffleWord]
  | bits width value => simp [moveTypeAccepts,ScalarType.acceptsRegister,ScalarType.accepts,shuffleWord,IntegerWidth.bits]
  | real format value =>
      cases format <;> simp [moveTypeAccepts,shuffleWord,IntegerWidth.bytes,IntegerWidth.bits,FloatFormat.bytes]
  | packedReal format lanes values =>
      simp [moveTypeAccepts,ScalarType.acceptsRegister,ScalarType.accepts,shuffleWord,IntegerWidth.bytes,IntegerWidth.bits]

theorem different_word_width_rejected (width : IntegerWidth) (format : FloatFormat)
    (value : ℝ) (different : width.bytes≠format.bytes) :
    requireMoveType (.raw width) (.real format value)=.error .operandType := by
  simp [requireMoveType,moveTypeAccepts,different]

noncomputable def sourceResult (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) : Source.M MachineState := do
  let checked ← Source.decodeSingleEntryModule PTX.Tests.OpaqueWordMoveSource.module []
  pure (MachineState.run checked.program geometry thread profile environment oracle 4)

theorem source_copy_reaches_exit (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) :
    (sourceResult geometry thread profile environment oracle).map MachineState.status=
      .ok .exited := rfl

theorem source_copy_uses_no_oracle (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) :
    (sourceResult geometry thread profile environment oracle).map MachineState.query=
      .ok 0 := rfl

def firstLiteral (program : List Instruction) : Option Scalar :=
  match program.head? with
  | some instruction =>
      match instruction.opcode with
      | .scalar (.move _ _ (.immediate value)) => some value
      | _ => none
  | none => none

theorem source_copy_keeps_literal (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) :
    (sourceResult geometry thread profile environment oracle).map (fun state=>state.registers 2) =
      (do
        let checked ← Source.decodeSingleEntryModule PTX.Tests.OpaqueWordMoveSource.module []
        pure (firstLiteral checked.program) : Source.M (Option Scalar)) := rfl

#print axioms width_matched_real_copy
#print axioms scalar_word_move_copies_actual_register
#print axioms word32_matches_shuffle_word
#print axioms different_word_width_rejected
#print axioms source_copy_reaches_exit
#print axioms source_copy_uses_no_oracle
#print axioms source_copy_keeps_literal
end PTX.Model.Tests.OpaqueWordMove
