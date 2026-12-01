import Common.PTX.Memory
import Common.PTX.MBarrierLife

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

namespace MachineState

noncomputable def mbarrierAddress (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : MBarrierInstruction) : Except MachineFault ByteAddress := do
  let raw ← s.memoryPointer geometry thread spec.address
  let check : EncodedScalar := ⟨8, by decide, fun _ => .bits 0⟩
  let access ← makeMemoryAccess environment (geometry.threadId thread) spec.space raw check
  match access.footprint.space with
  | .shared owner =>
      let requiresLocal := match spec.opcode with
        | .arrive .. | .expectTx _ | .completeTx _ => false
        | _ => true
      if requiresLocal && owner != (geometry.threadId thread).cta then
        throw (.memory "mbarrier init/inval/wait requires the executing CTA's shared memory")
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
    let address ← s.mbarrierAddress geometry thread environment spec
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

end MachineState
end PTX.Model
