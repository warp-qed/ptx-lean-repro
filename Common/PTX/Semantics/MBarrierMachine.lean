import Common.PTX.Semantics.Memory
import Common.PTX.MemoryModel.Protocols.MBarrierLife

namespace PTX.Model

inductive MBarrierOpcode where
  | initialize (layout : MBarrierLayout) (count : Operand)
  | invalidate
  | arrive (count : Operand) (drop : Bool) (expectTx : Option Operand)
      (noComplete : Bool) (tokenDst : Option Register)
  | expectTx (count : Operand)
  | completeTx (count : Operand)
  | wait (phaseKind : MBarrierPhaseKind) (parity : Bool) (target : Operand)
      (dst : Register) (report : Option (Register × Register))
      (tryWait : Bool) (timeHint : Option Operand)

structure MBarrierInstruction where
  space : AddressSpace
  address : MemoryOperand
  semantics : MemorySemantics
  scope : Scope
  opcode : MBarrierOpcode


/-- Legality of explicit PTX instructions. Internal async complete-tx records
have release semantics, but the explicit complete_tx instruction is relaxed.
Default qualifiers have already been normalized in this typed representation.
Target-architecture availability is a separate validation obligation. -/
def MBarrierInstruction.formValid (spec : MBarrierInstruction) : Prop :=
  (spec.space = .generic ∨ spec.space = .sharedCTA ∨ spec.space = .sharedCluster) ∧
  (spec.scope = .cta ∨ spec.scope = .cluster) ∧
  match spec.opcode with
  | .initialize .. | .invalidate =>
      spec.space ≠ .sharedCluster ∧ spec.semantics = .relaxed ∧ spec.scope = .cta
  | .expectTx _ | .completeTx _ => spec.semantics = .relaxed
  | .arrive _ _ tx noComplete _ =>
      (spec.semantics = .release ∨ spec.semantics = .relaxed) ∧
      (noComplete = true →
        spec.space ≠ .sharedCluster ∧ spec.semantics = .release ∧
        spec.scope = .cta ∧ tx = none)
  | .wait phase parity _ _ report _ _ =>
      spec.space ≠ .sharedCluster ∧
      (spec.semantics = .acquire ∨ spec.semantics = .relaxed) ∧
      (phase = .conditional → parity = true ∧ report = none)

instance (spec : MBarrierInstruction) : Decidable spec.formValid := by
  unfold MBarrierInstruction.formValid
  cases spec.opcode <;> infer_instance

/-- A remote shared-cluster arrival cannot return an opaque state token.
The check is on the resolved owner, including generic remote addresses. -/
def MBarrierInstruction.tokenTargetValid (spec : MBarrierInstruction)
    (issuer : ThreadId) (address : ByteAddress) : Prop :=
  match spec.opcode with
  | .arrive _ _ _ _ dst => dst = none ∨ address.space = .shared issuer.cta
  | _ => True

instance (spec : MBarrierInstruction) (issuer : ThreadId) (address : ByteAddress) :
    Decidable (spec.tokenTargetValid issuer address) := by
  unfold MBarrierInstruction.tokenTargetValid
  cases spec.opcode <;> infer_instance


/-- Distributed shared objects belong to the issuer's cluster. Init, inval,
wait and noComplete forms further require the executing CTA's object. -/
def MBarrierInstruction.targetOwnerValid (spec : MBarrierInstruction)
    (issuer : ThreadId) (owner : CTAId) : Prop :=
  owner.cluster = issuer.cta.cluster ∧
  match spec.opcode with
  | .arrive _ _ _ noComplete _ => noComplete = true → owner = issuer.cta
  | .expectTx _ | .completeTx _ => True
  | _ => owner = issuer.cta

instance (spec : MBarrierInstruction) (issuer : ThreadId) (owner : CTAId) :
    Decidable (spec.targetOwnerValid issuer owner) := by
  unfold MBarrierInstruction.targetOwnerValid
  cases spec.opcode <;> infer_instance

namespace MachineState

noncomputable def mbarrierAddress (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : MBarrierInstruction) : Except MachineFault ByteAddress := do
  let raw ← s.memoryPointer geometry thread spec.address
  let check : EncodedScalar := ⟨8, by decide, fun _ => .bits 0⟩
  let access ← makeMemoryAccess environment (geometry.threadId thread) spec.space raw check
  match access.footprint.space with
  | .shared owner =>
      if !decide (spec.targetOwnerValid (geometry.threadId thread) owner) then
        throw (.memory "mbarrier object owner is invalid for this instruction")
      return ⟨access.footprint.space, access.footprint.base⟩
  | _ => throw (.memory "mbarrier object requires shared memory")

def uint32Operand (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (operand : Operand) : Except MachineFault Nat := do
  let value ← bits 32 (← s.operand geometry thread operand)
  return value.toNat

/-- Return values remain oracle supplied. The object protocol independently
checks opaque token provenance, successful phase completion and reports. -/
noncomputable def evalMBarrier (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : MBarrierInstruction) : Except MachineFault MachineState := by
  classical
  exact do
    if !decide spec.formValid then
      throw (.memory "illegal explicit mbarrier instruction form")
    let address ← s.mbarrierAddress geometry thread environment spec
    if !decide (spec.tokenTargetValid (geometry.threadId thread) address) then
      throw (.memory "remote mbarrier arrival cannot return a state token")
    let (operation, state) ← match spec.opcode with
      | .initialize layout count =>
          pure (.initialize layout (← s.uint32Operand geometry thread count), s)
      | .invalidate => pure (.invalidate, s)
      | .expectTx count =>
          pure (.update (.expectTx (← s.uint32Operand geometry thread count)) none, s)
      | .completeTx count =>
          pure (.update (.completeTx (← s.uint32Operand geometry thread count)) none, s)
      | .arrive count drop tx noComplete dst =>
          let count ← s.uint32Operand geometry thread count
          let txValue ← match tx with
            | none => pure 0
            | some operand => s.uint32Operand geometry thread operand
          if tx.isSome && count != 1 then
            throw (.memory "mbarrier arrive.expect_tx has implicit arrival count one")
          if noComplete && tx.isSome then
            throw (.memory "mbarrier noComplete and expect_tx are different instruction forms")
          let (token, state) ← match dst with
            | none => pure (none, s)
            | some dst =>
                let token ← (readOracle oracle s.query >>= bits 64).mapError (fun _ => .oracleType)
                let state := { s with query := s.query + 1 }
                pure (some token, state.write dst (.bits 64 token))
          pure (.update (.arrive count drop txValue noComplete) token, state)
      | .wait phaseKind parity target dst report tryWait timeHint =>
          let target ← if parity then
              pure (.parity (← bits 32 (← s.operand geometry thread target)))
            else pure (.token (← bits 64 (← s.operand geometry thread target)))
          if timeHint.isSome && !tryWait then
            throw (.memory "timeHint is only defined for mbarrier.try_wait")
          let _ ← timeHint.mapM (s.uint32Operand geometry thread)
          let success ← match ← readOracle oracle s.query with
            | .predicate value => pure value
            | _ => throw .oracleType
          let state := { s with query := s.query + 1 }
          let state := state.write dst (.predicate success)
          let (payload, state) ← match report with
            | none => pure (none, state)
            | some (predicateDst, valueDst) =>
                let predicate ← match ← readOracle oracle state.query with
                  | .predicate value => pure value
                  | _ => throw .oracleType
                let value ← (readOracle oracle (state.query+1) >>= bits 8).mapError (fun _ => .oracleType)
                let next := { state with query := state.query + 2 }
                let next := (next.write predicateDst (.predicate predicate)).write
                  valueDst (.bits 8 value)
                pure (some (predicate, value), next)
          pure (.wait ⟨phaseKind, target, success, payload⟩, state)
    let record : MBarrierRecord := ⟨address, spec.semantics, spec.scope, operation⟩
    if !decide record.qualifiersValid then
      throw (.memory "illegal mbarrier semantic/scope/phase qualifier combination")
    let state : MachineState := { state with
      events := s.events ++ [
        { origin := .program ⟨geometry.threadId thread, s.instruction, 0, 0⟩
          kind := .mbarrier record }] }
    return state.advance


theorem explicit_mbarrier_invalid_form (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : MBarrierInstruction) (h : ¬ spec.formValid) :
    s.evalMBarrier geometry thread environment oracle spec =
      .error (.memory "illegal explicit mbarrier instruction form") := by
  simp [evalMBarrier,h]
  rfl

theorem explicit_mbarrier_remote_token_rejected (s : MachineState)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (spec : MBarrierInstruction) (address : ByteAddress)
    (hform : spec.formValid)
    (haddress : s.mbarrierAddress geometry thread environment spec = .ok address)
    (htoken : ¬ spec.tokenTargetValid (geometry.threadId thread) address) :
    s.evalMBarrier geometry thread environment oracle spec =
      .error (.memory "remote mbarrier arrival cannot return a state token") := by
  simp only [evalMBarrier,hform,haddress,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  simp [htoken,bind,pure,Except.bind,Except.pure]
  rfl

end MachineState
end PTX.Model
