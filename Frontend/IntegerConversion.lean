import Frontend.Scalar

namespace PTX.Model.Source

/-- Plain integer cvt only. Both register widths must exactly match their
instruction types. Narrow physical formats, larger physical registers,
floating conversions and extra modifiers are rejected until connected.
Volatile special-register sources remain explicit common operands. -/
def decodeIntegerConversionOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  match opcodeTokens opcode,operands with
  | ["cvt",destinationType,sourceType],[dst,source] =>
    let (destinationSigned,destinationWidth) ← sourceIntegerType destinationType
    let (sourceSigned,sourceWidth) ← sourceIntegerType sourceType
    let sourceType ← sourceScalarType sourceType
    return .scalar (.integerConvert
      ⟨sourceSigned,sourceWidth,destinationSigned,destinationWidth⟩
      (← destinationRegister env destinationWidth.bits dst)
      (← moveSource env sourceType source))
  | _,_ => throw "unsupported integer cvt types, qualifiers or operand count"

end PTX.Model.Source
