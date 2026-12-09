import Frontend.Scalar
import Common.PTX.Semantics.LdMatrixMachine
namespace PTX.Model.Source

/-- Exact tuple arity and declared register widths; literals and sinks are
rejected rather than converted into matrix operands. -/
def matrixRegisters (env : OperandEnvironment) (count : Nat) :
    PTX.Syntax.Operand → M (Fin count → Register)
  | .vector operands => do
    let registers ← operands.mapM (destinationRegister env 32)
    if h : registers.length=count then
      pure (fun i=>registers[i.val]'(by rw [h];exact i.isLt))
    else throw s!"matrix tuple requires exactly {count} registers"
  | _=>throw "matrix operand requires a register tuple"

def matrixHalfFormat : String → M FloatFormat
  | "f16"=>pure .f16 | "bf16"=>pure .bf16
  | _=>throw "matrix multiplicands require a supported half format"

def decodeMma16816Opcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  match opcodeTokens opcode,operands with
  | ["mma","sync","aligned","m16n8k16","row","col","f32",atype,btype,"f32"],[d,a,b,c]=>
    let format ← matrixHalfFormat atype
    unless atype=btype do throw "mixed half multiplicand formats are not supported"
    let destination ← matrixRegisters env 4 d
    unless ((List.finRange 4).map destination).Nodup do
      throw "matrix result register tuple must have distinct registers"
    let a ← matrixRegisters env 4 a
    let b ← matrixRegisters env 2 b
    let accumulator ← matrixRegisters env 4 c
    return .mma16816 ⟨format,destination,fun i=>.register (a i),
      fun i=>.register (b i),fun i=>.register (accumulator i)⟩
  | _,_=>throw "unsupported MMA shape, layout, qualifiers or operand count"

def matrixCount : String → M LdMatrixCount
  | "x1"=>pure .one | "x2"=>pure .two | "x4"=>pure .four
  | _=>throw "unsupported ldmatrix register count"

/-- ldmatrix.b16 does not itself encode f16/bf16. Symbolic half interpretation
is explicit model metadata; it is never guessed from an address or result. -/
def decodeLdMatrixOpcode (env : OperandEnvironment) (interpretation : Option FloatFormat)
    (opcode : String) (operands : List PTX.Syntax.Operand) : M Opcode := do
  let format ← match interpretation with
    | some format=>pure format
    | none=>throw "ldmatrix.b16 requires explicit symbolic half interpretation"
  unless format.isHalf do throw "ldmatrix m8n8.b16 supports symbolic f16/bf16"
  let (count,transpose,space) ← match opcodeTokens opcode with
    | ["ldmatrix","sync","aligned","m8n8",count,"b16"]=>
      pure (← matrixCount count,false,AddressSpace.generic)
    | ["ldmatrix","sync","aligned","m8n8",count,"trans","b16"]=>
      pure (← matrixCount count,true,AddressSpace.generic)
    | ["ldmatrix","sync","aligned","m8n8",count,space,"b16"]=>
      if space="shared" ∨ space="shared::cta" then pure (← matrixCount count,false,.sharedCTA)
      else throw "ldmatrix requires generic or shared::cta"
    | ["ldmatrix","sync","aligned","m8n8",count,"trans",space,"b16"]=>
      if space="shared" ∨ space="shared::cta" then pure (← matrixCount count,true,.sharedCTA)
      else throw "ldmatrix requires generic or shared::cta"
    | _=>throw "unsupported ldmatrix shape or qualifier combination"
  match operands with
  | [d,address]=>
    let destination ← matrixRegisters env count.registers d
    unless ((List.finRange count.registers).map destination).Nodup do
      throw "ldmatrix destination tuple must have distinct registers"
    return .ldMatrix ⟨count,transpose,format,space,← memoryOperand env address,destination,false⟩
  | _=>throw "ldmatrix requires a destination tuple and one memory operand"

end PTX.Model.Source
