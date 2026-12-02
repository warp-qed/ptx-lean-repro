import Frontend.Operands

namespace PTX.Model.Source

/-- Exact finite value of an IEEE binary literal. This is literal decoding,
not a runtime reinterpretation of an integer register as a floating value.
NaN/infinity have no value in the paper's exact-real abstraction and fail. -/
def finiteBinaryLiteral (exponentBits fractionBits bias raw : Nat) : M ℚ := do
  unless raw < 2^(1+exponentBits+fractionBits) do
    throw "floating literal exceeds its encoding width"
  let exponent := (raw / 2^fractionBits) % 2^exponentBits
  unless exponent+1 < 2^exponentBits do
    throw "NaN/infinity literal is outside the exact-real model"
  let fraction := raw % 2^fractionBits
  let significand := if exponent=0 then fraction else 2^fractionBits+fraction
  let binaryExponent : Int :=
    (if exponent=0 then (1:Int) else (exponent:Int))-(bias:Int)-(fractionBits:Int)
  let magnitude : ℚ := if 0 ≤ binaryExponent then
      (significand:ℚ)*(2:ℚ)^binaryExponent.toNat
    else (significand:ℚ)/(2:ℚ)^(-binaryExponent).toNat
  pure (if raw / 2^(exponentBits+fractionBits)=0 then magnitude else -magnitude)

/-- Only exact hexadecimal source forms are admitted here. Decimal constant
rounding/conversion and mixed-width literals remain explicitly unsupported. -/
def hexadecimalRealLiteral (format : FloatFormat) (text : String) : M ℚ := do
  match format,text.toList with
  | .f32,'0'::'f'::digitsText | .f32,'0'::'F'::digitsText =>
    unless digitsText.length=8 do throw "binary32 literal needs eight hex digits"
    let some raw := digits 16 hexDigit? digitsText 0 | throw "invalid binary32 literal"
    finiteBinaryLiteral 8 23 127 raw
  | .f64,'0'::'d'::digitsText | .f64,'0'::'D'::digitsText =>
    unless digitsText.length=16 do throw "binary64 literal needs sixteen hex digits"
    let some raw := digits 16 hexDigit? digitsText 0 | throw "invalid binary64 literal"
    finiteBinaryLiteral 11 52 1023 raw
  | _,_=>throw "floating literal requires a supported exact hexadecimal encoding"

noncomputable def realSourceOperand (env : OperandEnvironment) (format : FloatFormat) :
    PTX.Syntax.Operand → M PTX.Model.Operand
  | .register name | .symbol name =>
      return .register (←typedRegister env.registers (8*format.bytes) name)
  | .literal text=>do
      let value ← hexadecimalRealLiteral format text
      pure (.immediate (.real format (value:ℝ)))
  | _=>throw "floating source requires a register or supported floating literal"

end PTX.Model.Source
