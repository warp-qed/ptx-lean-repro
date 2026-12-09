import Frontend.Scalar
import Common.PTX.Semantics.Shuffle

namespace PTX.Model.Source

/-- Preserve the four explicit shfl.sync modes. Legacy shfl, other widths,
unknown qualifiers, malformed destinations and operand counts are rejected. -/
def shuffleMode : String → M ShuffleMode
  | "up"=>pure .up
  | "down"=>pure .down
  | "bfly"=>pure .butterfly
  | "idx"=>pure .index
  | _=>throw "unsupported shfl.sync mode"

def shuffleDestination (env : OperandEnvironment) :
    PTX.Syntax.Operand → M (Register × Option Register)
  | .pair [word,.sink]=>return (←destinationRegister env 32 word,none)
  | .pair [word,predicate]=>do
      let dst←destinationRegister env 32 word
      let pred←destinationRegister env 1 predicate
      if dst=pred then throw "shuffle destinations must differ"
      pure (dst,some pred)
  | word=>return (←destinationRegister env 32 word,none)

def decodeShuffleOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  let mode←match opcodeTokens opcode with
    | ["shfl","sync",mode,"b32"]=>shuffleMode mode
    | _=>throw "only explicit shfl.sync.mode.b32 is supported"
  let (destination,input,offset,clamp,members)←match operands with
    | [d,a,b,c,mask]=>pure (d,a,b,c,mask)
    | _=>throw "shfl.sync requires destination, input, offset, clamp and member mask"
  let (dst,pred)←shuffleDestination env destination
  let input←destinationRegister env 32 input
  return .shuffle ⟨mode,dst,pred,.register input,←bitOperand env 32 offset,
    ←bitOperand env 32 clamp,←bitOperand env 32 members⟩
end PTX.Model.Source
