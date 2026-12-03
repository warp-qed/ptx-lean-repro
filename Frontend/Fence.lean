import Frontend.Bulk
import Common.PTX.Unified

namespace PTX.Model.Source

/-- Exact source forms only. Directional, restricted, fabric and legacy membar
forms require separate metadata/target validation and are not erased. -/
def decodeFenceOpcode (opcode : String) (operands : List PTX.Syntax.Operand) : M Opcode := do
  unless operands.isEmpty do throw "supported fence form requires no operands"
  match opcodeTokens opcode with
  | ["fence",scope]=>return .fence .acqRel (← sourceScope scope)
  | ["fence","acq_rel",scope]=>return .fence .acqRel (← sourceScope scope)
  | ["fence","sc",scope]=>return .fence .sc (← sourceScope scope)
  | ["fence","proxy","alias"]=>pure .aliasFence
  | ["fence","proxy","async"]=>pure (.proxyFence (.async .all))
  | ["fence","proxy","async","global"]=>pure (.proxyFence (.async .global))
  | ["fence","proxy","async","shared::cta"]=>pure (.proxyFence (.async .sharedCTA))
  | ["fence","proxy","async","shared::cluster"]=>pure (.proxyFence (.async .sharedCluster))
  | _=>throw "unsupported fence spelling, semantics, proxy or restriction"

end PTX.Model.Source
