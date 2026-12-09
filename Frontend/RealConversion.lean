import Frontend.Real
import Frontend.IntegerConversion
import Common.PTX.Semantics.RealConversion

namespace PTX.Model.Source

def sourceConversionFormat : String → M FloatFormat
  | "f16"=>pure .f16 | "f32"=>pure .f32 | "f64"=>pure .f64
  | _=>throw "unsupported scalar float conversion format"

noncomputable def decodeRealConversionOpcode (env : OperandEnvironment)
    (opcode : String) (operands : List PTX.Syntax.Operand) : M Opcode:=do
  let (destination,source,rounding)←match opcodeTokens opcode with
    | ["cvt",destination,source]=>pure (destination,source,none)
    | ["cvt",rounding,destination,source]=>do
        pure (destination,source,some (←sourceRealRounding rounding))
    | _=>throw "unsupported scalar float cvt qualifiers"
  let destination←sourceConversionFormat destination
  let source←sourceConversionFormat source
  let [dst,value]:=operands | throw "scalar float cvt requires destination and source"
  let spec : RealConversionInstruction:=⟨source,destination,rounding,
    ←destinationRegister env (8*destination.bytes) dst,←realSourceOperand env source value⟩
  unless realConversionForm spec do throw "float cvt requires rounding exactly for precision-losing forms"
  pure (.realConversion spec)

/-- Integer conversion remains the original evaluator. Any represented float
format selects this separate exact-real conversion; qualifiers are retained
or rejected, never silently removed by integer fallback. -/
noncomputable def decodeNumericConversionOpcode (env : OperandEnvironment)
    (opcode : String) (operands : List PTX.Syntax.Operand) : M Opcode:=do
  if (opcodeTokens opcode).any (fun token=>["f16","f32","f64"].contains token) then
    decodeRealConversionOpcode env opcode operands
  else decodeIntegerConversionOpcode env opcode operands

end PTX.Model.Source
