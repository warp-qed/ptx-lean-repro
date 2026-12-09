import Common.PTX.Execution.Machine

namespace PTX.Model

/-- Scalar float-to-float conversion in the paper's exact-real abstraction.
The source/destination formats and actual rounding qualifier are retained;
this instruction does not provide IEEE bit reinterpretation. -/
structure RealConversionInstruction where
  sourceFormat : FloatFormat
  destinationFormat : FloatFormat
  rounding : Option FloatRounding
  dst : Register
  source : Operand

/-- Float rounding applies to a precision-losing conversion, not a plain
widening/copy. Integral rounding, BF16/TF32, packed, FTZ/saturation and wider
declared registers require their own connected forms. -/
def realConversionForm (spec : RealConversionInstruction) : Bool :=
  let supported : FloatFormat → Bool
    | .f16 | .f32 | .f64=>true
    | _=>false
  supported spec.sourceFormat && supported spec.destinationFormat &&
    if spec.destinationFormat.bytes<spec.sourceFormat.bytes then spec.rounding.isSome
    else spec.rounding.isNone

namespace MachineState

/-- Re-tag the same exact real, just as arithmetic abstracts numerical
rounding in the paper. No output/parameter/data Oracle is introduced. -/
def evalRealConversion (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : RealConversionInstruction) :
    Except MachineFault MachineState :=
  if realConversionForm spec then do
    let input←s.operand geometry thread spec.source
    let value←real spec.sourceFormat input
    pure (s.advance.write spec.dst (.real spec.destinationFormat value))
  else .error .operandType

end MachineState
end PTX.Model
