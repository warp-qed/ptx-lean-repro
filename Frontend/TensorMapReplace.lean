import Frontend.Bulk
import Common.PTX.Semantics.TensorMapReplace

namespace PTX.Model.Source

/-- Strict component decoder for the represented .tile.global_address field.
Unified dispatch keeps this field explicit. The separate mutable-global
TMA consumer/stream protocol gate is not relaxed by accepting an updater.
No rank, ordinal, enum or trailing qualifier is silently ignored. -/
def decodeTensorMapReplace (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M TensorMapReplaceInstruction := do
  let space ← match opcodeTokens opcode with
    | ["tensormap","replace","tile","global_address","b1024","b64"]=>pure AddressSpace.generic
    | ["tensormap","replace","tile","global_address","global","b1024","b64"]=>pure AddressSpace.global
    | ["tensormap","replace","tile","global_address","shared::cta","b1024","b64"]=>pure AddressSpace.sharedCTA
    | _=>throw "unsupported tensormap.replace mode/field/state-space/object-size/value-type form"
  let [address,value]:=operands | throw "tensormap.replace global_address needs address and64-bit replacement"
  return ⟨space,←memoryOperand env address,←bitOperand env 64 value⟩

end PTX.Model.Source
