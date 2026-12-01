import Common.PTX.Memory
import Common.PTX.AsyncTypes

namespace PTX.Model

inductive CopySize where
  | b4 | b8 | b16
  deriving DecidableEq, Repr

def CopySize.bytes : CopySize → Nat
  | .b4 => 4
  | .b8 => 8
  | .b16 => 16

theorem CopySize.positive (size : CopySize) : 0 < size.bytes := by
  cases size <;> decide

inductive CopyCache where
  | all | global
  deriving DecidableEq, Repr

inductive CopySourceExtent where
  | full
  | bytes (count : Operand)
  | ignore (predicate : PredicateOperand)

structure CpAsyncInstruction where
  size : CopySize
  cache : CopyCache
  source : MemoryOperand
  destination : MemoryOperand
  extent : CopySourceExtent

def paddedBytes {n : Nat} (payload : Fin n → SymbolicByte) (size : Nat) :
    Fin size → SymbolicByte :=
  fun i => if h : i.val < n then payload ⟨i.val, h⟩ else .bits 0

theorem paddedBytes_prefix {n size : Nat} (payload : Fin n → SymbolicByte)
    (i : Fin size) (h : i.val < n) :
    paddedBytes payload size i = payload ⟨i.val, h⟩ := by
  simp [paddedBytes, h]

theorem paddedBytes_zero {n size : Nat} (payload : Fin n → SymbolicByte)
    (i : Fin size) (h : n ≤ i.val) :
    paddedBytes payload size i = .bits 0 := by
  simp [paddedBytes, Nat.not_lt.mpr h]

namespace MachineState

/-- An issue emits its own ordinary control event, plus logically distinct
source/destination data events outside po. Whole transfer payloads do not
assert scalar single-copy atomicity: both data operations are weak. Completion
and internal-copy ordering are supplied by the construct layer, not list order.
The byte-granularity correspondence remains a required semantic review item. -/
noncomputable def evalCpAsync (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : CpAsyncInstruction) : Except MachineFault MachineState := do
  if spec.cache == .global && spec.size != .b16 then
    throw (.memory "cp.async.cg requires copy size 16")
  let source ← s.memoryPointer geometry thread spec.source
  let destination ← s.memoryPointer geometry thread spec.destination
  let count ← match spec.extent with
    | .full => pure spec.size.bytes
    | .bytes operand =>
        let bits ← bits 32 (← s.operand geometry thread operand)
        pure bits.toNat
    | .ignore predicate =>
        let ignore ← s.predicate predicate
        pure (if ignore then 0 else spec.size.bytes)
  if count > spec.size.bytes then
    throw (.memory "cp.async source extent exceeds copy size")
  let (sourceAccess, destinationPayload, query) ←
    if hcount : 0 < count then
      let encoded ← readOracleBytes oracle s.query count hcount
      let access ← makeMemoryAccess environment (geometry.threadId thread)
        .global source encoded spec.size.bytes
      let padded : EncodedScalar :=
        ⟨spec.size.bytes, spec.size.positive, paddedBytes encoded.bytes spec.size.bytes⟩
      pure (some access, padded, s.query + 1)
    else
      let zeros : EncodedScalar :=
        ⟨spec.size.bytes, spec.size.positive, fun _ => .bits 0⟩
      pure (none, zeros, s.query)
  let destinationAccess ← makeMemoryAccess environment (geometry.threadId thread)
    .sharedCTA destination destinationPayload spec.size.bytes
  let issuer := geometry.threadId thread
  let attributes : MemoryAttributes := ⟨.weak, none, .generic⟩
  let readEvents : List (Event SymbolicByte) := match sourceAccess with
    | none => []
    | some access =>
        [{ origin := .asynchronous issuer s.instruction 0 0
           kind := .memory
             { issuer := .gpuThread issuer
               kind := .load
               attributes := attributes
               read := some access
               write := none } }]
  let writeEvent : Event SymbolicByte :=
    { origin := .asynchronous issuer s.instruction 0 1
      kind := .memory
        { issuer := .gpuThread issuer
          kind := .store
          attributes := attributes
          read := none
          write := some destinationAccess } }
  let issueEvent : Event SymbolicByte :=
    { origin := .program ⟨issuer, s.instruction, 0, 0⟩
      kind := .asyncIssue ⟨⟨issuer, s.instruction, 0⟩, .group .copy⟩ }
  let next : MachineState :=
    { s with query := query, events := s.events ++ [issueEvent] ++ readEvents ++ [writeEvent] }
  return next.advance

end MachineState
end PTX.Model
