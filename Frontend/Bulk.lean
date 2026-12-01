import Frontend.Async

namespace PTX.Model.Source

/-- Opcode components are split by the ASCII separator without interpreting
any identifier. Character-list recursion keeps source decoding reducible in
the Lean kernel; list order is the written qualifier order. -/
def opcodeTokensAux : List Char → List Char → List String
  | [], reversed => [String.ofList reversed.reverse]
  | '.' :: rest, reversed => String.ofList reversed.reverse :: opcodeTokensAux rest []
  | c :: rest, reversed => opcodeTokensAux rest (c :: reversed)

def opcodeTokens (opcode : String) : List String := opcodeTokensAux opcode.toList []

def sourceScope : String → M Scope
  | "cta" => pure .cta | "cluster" => pure .cluster
  | "gpu" => pure .gpu | "sys" => pure .sys
  | name => throw s!"unknown PTX scope {name}"

/-- Strong bulk copies require both an explicit scope and .b128 element type.
Unrecognized or duplicated qualifiers are not discarded. -/
def bulkSemantics (tokens : List String) : M (BulkCopySemantics × List String) := do
  match tokens with
  | "weak" :: rest => pure (.weak,rest)
  | "relaxed" :: scope :: rest =>
      unless rest.getLast? = some "b128" do throw "relaxed bulk copy requires .b128"
      return (.relaxed (← sourceScope scope),rest.dropLast)
  | rest => pure (.weak,rest)

def bulkRoute : List String → M BulkCopyRoute
  | ["shared::cta","global","mbarrier::complete_tx::bytes"] => pure .globalToCTA
  | ["shared::cluster","global","mbarrier::complete_tx::bytes"] => pure .globalToCluster
  | ["shared::cluster","shared::cta","mbarrier::complete_tx::bytes"] => pure .ctaToCluster
  | ["global","shared::cta","bulk_group"] => pure .ctaToGlobal
  | _ => throw "unsupported bulk-copy route/qualifier/completion form"

def bulkBarrierSpace : BulkCopyRoute → AddressSpace
  | .globalToCTA => .sharedCTA
  | _ => .sharedCluster

def decodeBulkTransfer (env : OperandEnvironment) (tokens : List String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  let (semantics,tokens) ← bulkSemantics tokens
  let hint := tokens.getLast? = some "L2::cache_hint"
  let routeTokens := if hint then tokens.dropLast else tokens
  let route ← bulkRoute routeTokens
  match semantics with
  | .relaxed scope =>
      if route = .ctaToCluster ∧ scope ≠ .cta ∧ scope ≠ .cluster then
        throw "shared-to-shared relaxed bulk copy requires cta/cluster scope"
  | .weak => pure ()
  if hint ∧ route = .ctaToCluster then throw "cache hint requires global endpoint"
  let (args,policy) ← if hint then
      match operands.reverse with
      | policy :: args => do pure (args.reverse,some (← bitOperand env 64 policy))
      | _ => throw "missing bulk cache-policy operand"
    else pure (operands,none)
  let (destination,source,size,barrier) ←
    if route = .ctaToGlobal then
      match args with
      | [dst,src,n] => pure (dst,src,n,none)
      | _ => throw "bulk-group copy requires destination, source and size"
    else
      match args with
      | [dst,src,n,bar] =>
          pure (dst,src,n,some (bulkBarrierSpace route,← memoryOperand env bar))
      | _ => throw "incoming bulk copy requires destination, source, size and mbarrier"
  return .bulkCopy ⟨route,semantics,← memoryOperand env source,
    ← memoryOperand env destination,← bitOperand env 32 size,barrier,policy⟩

/-- One tensor-map source contains the descriptor address and exactly two
coordinate operands. No coordinate, descriptor or data payload is invented. -/
def tensor2DSource (env : OperandEnvironment) :
    PTX.Syntax.Operand → M (MemoryOperand × PTX.Model.Operand × PTX.Model.Operand)
  | .address [map,.vector [x,y]] => do
      return (← memoryOperand env (.address [map]),← bitOperand env 32 x,← bitOperand env 32 y)
  | _ => throw "2D tensor source requires [map, {x, y}]"

def tensorDestination : String → M AddressSpace
  | "shared::cta" => pure .sharedCTA
  | "shared::cluster" => pure .sharedCluster
  | _ => throw "incoming TMA destination must be shared::cta or shared::cluster"

/-- Decode the implemented .tile/cta_group::1 incoming 2D backend. Explicit
reporting, multicast, gather/scatter, alternate ranks and stores remain errors. -/
def decodeTensor2D (env : OperandEnvironment) (tokens : List String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  unless (tokens.filter (· == "tile")).length ≤ 1 ∧
      (tokens.filter (· == "cta_group::1")).length ≤ 1 do
    throw "duplicate tensor mode/CTA-group qualifier"
  let tokens := tokens.filter (fun t => t != "tile" && t != "cta_group::1")
  let (space,hint) ← match tokens with
    | ["2d",destination,"global","mbarrier::complete_tx::bytes"] =>
        pure (← tensorDestination destination,false)
    | ["2d",destination,"global","mbarrier::complete_tx::bytes","L2::cache_hint"] =>
        pure (← tensorDestination destination,true)
    | _ => throw "unsupported tensor-copy rank/route/mode/completion form"
  let (args,policy) ← if hint then
      match operands.reverse with
      | policy :: args => do pure (args.reverse,some (← bitOperand env 64 policy))
      | _ => throw "missing TMA cache-policy operand"
    else pure (operands,none)
  match args with
  | [destination,source,barrier] =>
      let (map,x,y) ← tensor2DSource env source
      return .tma2D ⟨map,x,y,← memoryOperand env destination,space,
        ← memoryOperand env barrier,space,policy⟩
  | _ => throw "incoming 2D TMA requires destination, tensor source and mbarrier"

def decodeBulkOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode :=
  match opcodeTokens opcode with
  | "cp" :: "async" :: "bulk" :: "tensor" :: tokens =>
      decodeTensor2D env tokens operands
  | "cp" :: "async" :: "bulk" :: tokens =>
      decodeBulkTransfer env tokens operands
  | _ => throw "bulk-copy opcode required"

/-- Dispatch by source family, without retrying malformed transfers as another
instruction. Async group controls retain their own decoder and family. -/
def decodeCopyOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode :=
  match opcode with
  | "cp.async.bulk.commit_group" | "cp.async.bulk.wait_group"
  | "cp.async.bulk.wait_group.read" => decodeAsyncOpcode env opcode operands
  | _ => match opcodeTokens opcode with
    | "cp" :: "async" :: "bulk" :: _ => decodeBulkOpcode env opcode operands
    | _ => decodeAsyncOpcode env opcode operands

def decodeCopyInstruction (env : OperandEnvironment) :
    PTX.Syntax.Statement → M Instruction
  | .instruction guard opcode operands => do
      let predicate ← guard.mapM fun (name,negate) => do
        return { register := ← typedRegister env.registers 1 name,negate := negate }
      return ⟨predicate,← decodeCopyOpcode env opcode operands⟩
  | _ => throw "instruction statement required"

end PTX.Model.Source
