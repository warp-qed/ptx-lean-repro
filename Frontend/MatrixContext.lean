import Frontend.Entry
namespace PTX.Model.Source

/-- Raw half-word instructions need the symbolic floating interpretation that
the paper's real-fragment abstraction assigns to their operands. No memory
values, output matrix or expected result can be supplied here. -/
structure SourceModelConfig where
  rawHalfInterpretation : Option FloatFormat := none

noncomputable def decodeEntryOpcodeWithModel (env : OperandEnvironment) (labels : List (String × Nat))
    (model : SourceModelConfig) (opcode : String) (operands : List PTX.Syntax.Operand) : M Opcode :=
  match opcodeTokens opcode with
  | "ldmatrix" :: _=>decodeLdMatrixOpcode env model.rawHalfInterpretation opcode operands
  | _=>decodeEntryOpcode env labels opcode operands

noncomputable def decodeEntryInstructionWithModel (env : OperandEnvironment) (labels : List (String × Nat))
    (model : SourceModelConfig) : PTX.Syntax.Statement → M Instruction
  | .instruction guard opcode operands=>do
    let predicate ← guard.mapM fun (name,negate)=>do
      return {register:=←typedRegister env.registers 1 name,negate:=negate}
    return ⟨predicate,←decodeEntryOpcodeWithModel env labels model opcode operands⟩
  | _=>throw "instruction statement required"

noncomputable def decodeFlatEntryBodyWithModel (entry : PTX.Syntax.Function) (symbols : List AddressSymbol)
    (model : SourceModelConfig) : M (List Instruction) := do
  unless entry.header.contains ".entry" ∧ !entry.header.contains ".func" do
    throw "entry body decoder cannot decode a device function"
  let body ← indexFlatEntryBody entry.body
  let classes ← registerClasses body.declarations
  let env : OperandEnvironment:=⟨classes,symbols⟩
  body.instructions.mapM (decodeEntryInstructionWithModel env body.labels model)

end PTX.Model.Source
