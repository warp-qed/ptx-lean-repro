import Common.PTX.Base.ParameterInput

namespace PTX.Model.NativeFloatInput

/-- Standard binary encodings for host input abstraction only.
TF32 is an execution format, with no host parameter encoding selected here. -/
def encoding : FloatFormat → Option (Nat × Nat × Nat)
  | .f16=>some (5,10,15)
  | .bf16=>some (8,7,127)
  | .f32=>some (8,23,127)
  | .f64=>some (11,52,1023)
  | .tf32=>none

def scale (exponent : Int) : ℚ :=
  if exponent<0 then 1/(2^exponent.natAbs : ℚ) else (2^exponent.toNat : ℚ)

/-- Decode the exact rational value of a finite little-endian IEEE-style
binary word. Both zero signs map to real zero, as required by the paper
abstraction. Subnormals are retained. NaN/infinity and TF32 are rejected.
No host floating primitive, rounding arithmetic or Oracle is used. -/
def decodeFinite (format : FloatFormat) (bits : BitVec (8*format.bytes)) : Option ℚ := do
  let (exponentBits,fractionBits,bias)←encoding format
  let exponent:=(bits.toNat/2^fractionBits)%2^exponentBits
  let fraction:=bits.toNat%2^fractionBits
  if exponent=2^exponentBits-1 then none else
    let significand:=if exponent=0 then fraction else 2^fractionBits+fraction
    let power:=(if exponent=0 then 1 else (exponent : Int))-(bias : Int)-(fractionBits : Int)
    let magnitude:=(significand : ℚ)*scale power
    pure (if (bits.toNat/2^(8*format.bytes-1))%2=1 then -magnitude else magnitude)

end PTX.Model.NativeFloatInput
