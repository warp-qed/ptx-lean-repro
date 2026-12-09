import Frontend.Bulk
import Common.PTX.Execution.Unified

namespace PTX.Model.Source

/-- Exact source forms only. Restricted, fabric and legacy membar
forms require separate metadata/target validation and are not erased. -/
def decodeFenceOpcode (opcode : String) (operands : List PTX.Syntax.Operand)
    (env : OperandEnvironment := ⟨[],[]⟩) : M Opcode := do
  match opcodeTokens opcode,operands with
  | ["fence","proxy","tensormap::generic","release",scope],[] =>
      return .proxyFence (.tensormapRelease (← sourceScope scope))
  | ["fence","proxy","tensormap::generic","acquire",scope],[address,size] =>
      unless (← unsignedConstant 32 size)=128 do
        throw "tensor-map acquire fence requires the literal size 128"
      return .proxyFence (.tensormapAcquire (← sourceScope scope) (← memoryOperand env address))
  | _,_ =>
      unless operands.isEmpty do throw "supported fence form requires no operands"
      match opcodeTokens opcode with
      | ["fence",scope]=>return .fence .acqRel (← sourceScope scope)
      | ["fence","acq_rel",scope]=>return .fence .acqRel (← sourceScope scope)
      | ["fence","acquire",scope]=>return .fence .acquire (← sourceScope scope)
      | ["fence","release",scope]=>return .fence .release (← sourceScope scope)
      | ["fence","sc",scope]=>return .fence .sc (← sourceScope scope)
      | ["fence","proxy","alias"]=>pure .aliasFence
      | ["fence","proxy","async"]=>pure (.proxyFence (.async .all))
      | ["fence","proxy","async","global"]=>pure (.proxyFence (.async .global))
      | ["fence","proxy","async","shared::cta"]=>pure (.proxyFence (.async .sharedCTA))
      | ["fence","proxy","async","shared::cluster"]=>pure (.proxyFence (.async .sharedCluster))
      | _=>throw "unsupported fence spelling, semantics, proxy or restriction"

end PTX.Model.Source
