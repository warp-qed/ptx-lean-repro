import Common.PTX.MemoryModel.Protocols.MBarrierCounts
import Common.PTX.Base.Scope

namespace PTX.Model

inductive MBarrierPhaseKind where
  | primary | conditional
  deriving DecidableEq, Repr

inductive MBarrierWaitTarget where
  | token (value : BitVec 64)
  | parity (value : BitVec 32)
  deriving DecidableEq, Repr

def MBarrierWaitTarget.isParity : MBarrierWaitTarget → Bool
  | .parity _ => true
  | .token _ => false

structure MBarrierWaitRecord where
  phaseKind : MBarrierPhaseKind
  target : MBarrierWaitTarget
  success : Bool
  report : Option (Bool × BitVec 8)
  deriving DecidableEq, Repr

inductive MBarrierOperation where
  | initialize (layout : MBarrierLayout) (count : Nat)
  | invalidate
  | update (operation : MBarrierCountUpdate) (token : Option (BitVec 64))
  | wait (record : MBarrierWaitRecord)
  deriving DecidableEq, Repr

/-- Opaque-object control operation, separate from ordinary byte loads/stores.
State-space/alignment/allocated-byte checks are performed by the instruction
layer; the graph protocol resolves this address to an object identity. -/
structure MBarrierRecord where
  address : ByteAddress
  semantics : MemorySemantics
  scope : Scope
  operation : MBarrierOperation

def MBarrierRecord.hasRelease (record : MBarrierRecord) : Bool :=
  match record.operation with
  | .update (.arrive ..) _ | .update (.completeTx _) _ =>
      record.semantics == .release
  | _ => false

def MBarrierRecord.hasAcquire (record : MBarrierRecord) : Bool :=
  match record.operation with
  | .wait wait => wait.success && record.semantics == .acquire
  | _ => false

/-- Scope/form combinations for the object protocol, without architecture
availability or ISA UB-freedom claims. Only an arrival can return a token. -/
def MBarrierRecord.qualifiersValid (record : MBarrierRecord) : Prop :=
  (record.scope = .cta ∨ record.scope = .cluster) ∧
  match record.operation with
  | .initialize .. | .invalidate => record.semantics = .relaxed
  | .update (.arrive ..) _ =>
      record.semantics = .release ∨ record.semantics = .relaxed
  | .update (.expectArrival _) token =>
      record.semantics = .relaxed ∧ token = none
  | .update (.expectTx _) token =>
      record.semantics = .relaxed ∧ token = none
  | .update (.completeTx _) token =>
      (record.semantics = .release ∨ record.semantics = .relaxed) ∧ token = none
  | .wait wait =>
      (record.semantics = .acquire ∨ record.semantics = .relaxed) ∧
      (wait.phaseKind = .conditional →
        wait.target.isParity = true ∧ wait.report = none)

instance (record : MBarrierRecord) : Decidable record.qualifiersValid := by
  unfold MBarrierRecord.qualifiersValid
  cases record.operation
  all_goals try infer_instance
  case update operation token =>
    cases operation <;> infer_instance

end PTX.Model
