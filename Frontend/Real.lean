import Frontend.Scalar
import Common.PTX.Admission
import Frontend.RealLiteral

namespace PTX.Model.Source

def sourceRealFormat : String → M FloatFormat
  | "f32"=>pure .f32 | "f64"=>pure .f64
  | _=>throw "this scalar real profile requires f32/f64"

def sourceRealRounding : String → M FloatRounding
  | "rn"=>pure .rn | "rz"=>pure .rz | "rm"=>pure .rm | "rp"=>pure .rp
  | _=>throw "unsupported floating rounding modifier"

def realBinaryName : String → M RealBinary
  | "add"=>pure .add | "sub"=>pure .sub | "mul"=>pure .mul
  | "div"=>pure .div | "min"=>pure .min | "max"=>pure .max
  | _=>throw "unsupported floating binary operation"

noncomputable def decodeRealBinary (env : OperandEnvironment) (operation type : String)
    (rounding : Option String) (operands : List PTX.Syntax.Operand) : M Opcode := do
  let op ← realBinaryName operation
  let format ← sourceRealFormat type
  let round ← rounding.mapM sourceRealRounding
  let mode : FloatMode:=⟨round,.precise,false,false⟩
  unless foundationRealBinaryForm op format mode do
    throw "unsupported floating binary qualifiers"
  match operands with
  | [dst,a,b]=>return .scalar (.realBinary op format mode
      (←destinationRegister env (8*format.bytes) dst)
      (←realSourceOperand env format a) (←realSourceOperand env format b))
  | _=>throw "floating binary operation needs destination and two sources"

noncomputable def decodeExp2 (env : OperandEnvironment)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  match operands with
  | [dst,a]=>return .scalar (.realUnary .exp2 .f32 ⟨none,.approx,false,false⟩
      (←destinationRegister env 32 dst) (←realSourceOperand env .f32 a))
  | _=>throw "ex2.approx.f32 needs destination and one source"


/-- The exact modifier is retained in the common opcode. Other qualifier
combinations fail explicitly until their own frontend/profile is connected. -/
noncomputable def decodeEntryRealOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  match opcodeTokens opcode,operands with
  | ["mov",ty],[dst,source]=>
    let format ←sourceRealFormat ty
    return .scalar (.move (.float format)
      (←destinationRegister env (8*format.bytes) dst) (←realSourceOperand env format source))
  | ["fma",rounding,ty],[dst,a,b,c]=>
    let format ←sourceRealFormat ty
    let mode : FloatMode:=⟨some (←sourceRealRounding rounding),.precise,false,false⟩
    return .scalar (.realFma format mode (←destinationRegister env (8*format.bytes) dst)
      (←realSourceOperand env format a) (←realSourceOperand env format b)
      (←realSourceOperand env format c))
  | ["ex2","approx","f32"],_=>decodeExp2 env operands
  | [operation,ty],[_,_,_]=>decodeRealBinary env operation ty none operands
  | [operation,rounding,ty],[_,_,_]=>decodeRealBinary env operation ty (some rounding) operands
  | _,_=>throw "unsupported scalar real opcode, qualifiers or operand count"

/-- Wide MAD reads the addend at the destination width, not source width. -/
def decodeIntegerMadOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  match opcodeTokens opcode,operands with
  | ["mad",part,ty],[dst,a,b,c]=>
    let (signed,width) ←sourceIntegerType ty
    let part ←match part with
      | "lo"=>pure ProductPart.low | "hi"=>pure .high | "wide"=>pure .wide
      | _=>throw "unsupported integer MAD product part"
    if part=.wide ∧ width=.w64 then throw "mad.wide supports 16/32-bit multiplicands"
    let destinationWidth:=MachineState.productWidth part width.bits
    return .scalar (.integerMad part signed width
      (←destinationRegister env destinationWidth dst)
      (←bitOperand env width.bits a) (←bitOperand env width.bits b)
      (←bitOperand env destinationWidth c))
  | _,_=>throw "unsupported integer MAD form"

end PTX.Model.Source
