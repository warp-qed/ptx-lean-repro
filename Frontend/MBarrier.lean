
import Frontend.Scalar

namespace PTX.Model.Source

/-- Written qualifiers are retained by category. Defaults apply only to
omitted qualifiers; unknown, repeated and conflicting tokens are errors. -/
structure MBarrierQualifiers where
  space : Option AddressSpace := none
  semantics : Option MemorySemantics := none
  scope : Option Scope := none
  layout : Option MBarrierLayout := none
  phase : Option MBarrierPhaseKind := none
  parity : Bool := false
  expectTx : Bool := false
  noComplete : Bool := false

def mbarrierQualifier (q : MBarrierQualifiers) (token : String) : M MBarrierQualifiers := do
  match token with
  | "shared" | "shared::cta" =>
      if q.space.isSome then throw "duplicate mbarrier state space"
      pure {q with space := some .sharedCTA}
  | "shared::cluster" =>
      if q.space.isSome then throw "duplicate mbarrier state space"
      pure {q with space := some .sharedCluster}
  | "release" | "acquire" | "relaxed" =>
      if q.semantics.isSome then throw "duplicate mbarrier semantics"
      let sem := if token = "release" then .release else if token = "acquire" then .acquire else .relaxed
      pure {q with semantics := some sem}
  | "cta" | "cluster" =>
      if q.scope.isSome then throw "duplicate mbarrier scope"
      pure {q with scope := some (← sourceScope token)}
  | "layout::v0" | "layout::v1" =>
      if q.layout.isSome then throw "duplicate mbarrier layout"
      pure {q with layout := some (if token = "layout::v0" then .v0 else .v1)}
  | "phase_type::primary" | "phase_type::conditional" =>
      if q.phase.isSome then throw "duplicate mbarrier phase kind"
      pure {q with phase := some (if token = "phase_type::primary" then .primary else .conditional)}
  | "parity" =>
      if q.parity then throw "duplicate mbarrier parity"
      pure {q with parity := true}
  | "expect_tx" =>
      if q.expectTx then throw "duplicate mbarrier expect_tx"
      pure {q with expectTx := true}
  | "noComplete" =>
      if q.noComplete then throw "duplicate mbarrier noComplete"
      pure {q with noComplete := true}
  | _ => throw s!"unsupported mbarrier qualifier {token}"

def mbarrierSemScope (q : MBarrierQualifiers) (defaultSemantics : MemorySemantics) :
    M (MemorySemantics × Scope) :=
  match q.semantics,q.scope with
  | none,none => pure (defaultSemantics,.cta)
  | some sem,some scope => pure (sem,scope)
  | _,_ => throw "mbarrier semantics and scope must be specified together"

def mbarrierTokenDestination (env : OperandEnvironment) :
    PTX.Syntax.Operand → M (Option Register)
  | .sink => pure none
  | operand => do pure (some (← destinationRegister env 64 operand))

def checkedMBarrierOpcode (q : MBarrierQualifiers) (sem : MemorySemantics) (scope : Scope)
    (address : MemoryOperand) (operation : MBarrierOpcode) : M Opcode := do
  let spec : MBarrierInstruction := ⟨q.space.getD .generic,address,sem,scope,operation⟩
  unless spec.formValid do throw "illegal explicit mbarrier qualifier/form combination"
  pure (.mbarrier spec)

/-- Source forms for the implemented explicit object operations. Token
provenance, counts, ownership and observed phase success remain checked by
the actual interpreter/protocol. Multicast and report destinations are not
accepted by this partial source decoder. -/
def decodeMBarrierOpcode (env : OperandEnvironment) (opcode : String)
    (operands : List PTX.Syntax.Operand) : M Opcode := do
  let (operation,tokens) ← match opcodeTokens opcode with
    | "mbarrier" :: operation :: tokens => pure (operation,tokens)
    | _ => throw "mbarrier opcode required"
  unless tokens.getLast? = some "b64" do throw "mbarrier requires .b64"
  let q ← tokens.dropLast.foldlM mbarrierQualifier {}
  let noWait := !q.parity && q.phase.isNone
  match operation with
  | "init" | "inval" =>
      unless noWait && !q.expectTx && !q.noComplete &&
          q.semantics.isNone && q.scope.isNone do
        throw "init/inval do not accept wait/arrival/semantic qualifiers"
      if operation = "inval" && q.layout.isSome then throw "inval has no layout qualifier"
      match operation,operands with
      | "init",[address,count] =>
          checkedMBarrierOpcode q .relaxed .cta (← memoryOperand env address)
            (.initialize (q.layout.getD .v0) (← bitOperand env 32 count))
      | "inval",[address] =>
          checkedMBarrierOpcode q .relaxed .cta (← memoryOperand env address) .invalidate
      | _,_ => throw "invalid mbarrier init/inval operands"
  | "expect_tx" | "complete_tx" =>
      unless noWait && !q.expectTx && !q.noComplete && q.layout.isNone do
        throw "transaction update has unsupported extra qualifiers"
      let (sem,scope) ← mbarrierSemScope q .relaxed
      match operands with
      | [address,count] =>
          let count ← bitOperand env 32 count
          checkedMBarrierOpcode q sem scope (← memoryOperand env address)
            (if operation = "expect_tx" then .expectTx count else .completeTx count)
      | _ => throw "transaction update requires address and 32-bit count"
  | "arrive" | "arrive_drop" =>
      unless noWait && q.layout.isNone && !(q.expectTx && q.noComplete) do
        throw "invalid arrival phase/layout/expect_tx/noComplete combination"
      let (sem,scope) ← mbarrierSemScope q .release
      let (state,address,count) ← match operands with
        | [state,address] =>
            if q.expectTx || q.noComplete then throw "arrival form requires explicit count"
            pure (state,address,PTX.Syntax.Operand.literal "1")
        | [state,address,count] => pure (state,address,count)
        | _ => throw "arrival requires state, address and optional count"
      let destination ← mbarrierTokenDestination env state
      let count ← bitOperand env 32 count
      checkedMBarrierOpcode q sem scope (← memoryOperand env address)
        (.arrive (if q.expectTx then .immediate (.bits 32 1) else count)
          (operation = "arrive_drop") (if q.expectTx then some count else none)
          q.noComplete destination)
  | "test_wait" | "try_wait" =>
      unless !q.expectTx && !q.noComplete && q.layout.isNone do
        throw "wait does not accept arrival/layout qualifiers"
      let (sem,scope) ← mbarrierSemScope q .acquire
      let (destination,address,target,timeHint) ← match operands with
        | [destination,address,target] => pure (destination,address,target,none)
        | [destination,address,target,hint] =>
            if operation != "try_wait" then throw "timeHint requires try_wait"
            pure (destination,address,target,some hint)
        | _ => throw "wait report/multicast or other operand forms are unsupported"
      let destination ← destinationRegister env 1 destination
      let target ← bitOperand env (if q.parity then 32 else 64) target
      let hint ← timeHint.mapM (bitOperand env 32)
      checkedMBarrierOpcode q sem scope (← memoryOperand env address)
        (.wait (q.phase.getD .primary) q.parity target destination none
          (operation = "try_wait") hint)
  | _ => throw s!"unsupported mbarrier operation {operation}"

end PTX.Model.Source
