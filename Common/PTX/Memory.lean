import Common.PTX.Machine
import Common.PTX.Addressing

namespace PTX.Model

structure MemoryOperand where
  base : Operand
  offset : BitVec 32

structure ScalarLoad where
  type : ScalarType
  space : AddressSpace
  attributes : MemoryAttributes
  dst : Register
  address : MemoryOperand

structure ScalarStore where
  type : ScalarType
  space : AddressSpace
  attributes : MemoryAttributes
  value : Operand
  address : MemoryOperand

structure MemoryEnvironment where
  addressing : AddressModel
  layout : Layout

/-- PTX 9.4 §§9.7.10.1–9.7.10.2: strong ordinary accesses require
resolved global/shared storage; volatile also permits local storage. Checking
the resolved space is essential for generic addresses. -/
def ordinaryMemorySemanticsIn (semantics : MemorySemantics) (space : MemorySpace) : Bool :=
  match semantics,space with
  | .weak,_ => true
  | .volatile,.global _ | .volatile,.shared _ | .volatile,.local _ => true
  | .volatile,_ => false
  | _,.global _ | _,.shared _ => true
  | _,_ => false

/-- MemorySpace.kernelParam represents entry parameters, not writable
device-function argument frames (which this model has not implemented). -/
def ordinaryStoreWritable : MemorySpace → Bool
  | .global _ | .shared _ | .local _ | .functionParam .. => true
  | .constant _ | .kernelParam .. => false


namespace MachineState

/-- A memory-to-memory transfer can transport symbolic bytes, including real
fragments, without interpreting them as a scalar register or IEEE bit pattern. -/
def readOracleBytes (oracle : Oracle) (query size : Nat) (positive : 0 < size) :
    Except MachineFault EncodedScalar :=
  match oracle query with
  | .bytes actual payload =>
      if h : actual = size then
        .ok ⟨size, positive, fun i => payload (i.cast h.symm)⟩
      else .error .oracleType
  | _ => .error .oracleType

def pointerBits : Scalar → Except MachineFault (BitVec 64)
  | .bits width value =>
      if 0 < width ∧ width ≤ 64 then .ok (value.setWidth 64)
      else .error .operandType
  | _ => .error .operandType

def memoryPointer (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (address : MemoryOperand) :
    Except MachineFault (BitVec 64) := do
  let base ← pointerBits (← s.operand geometry thread address.base)
  return base + BitVec.ofInt 64 address.offset.toInt

/-- Check the whole scalar footprint before emitting a memory event. Allocated
bytes and generic-window translation are explicit, not guessed from outcomes. -/
noncomputable def makeMemoryAccess (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (value : EncodedScalar)
    (alignment : Nat := value.size) :
    Except MachineFault (MemoryAccess SymbolicByte) := by
  classical
  exact do
    let address ← match environment.addressing.resolve thread space raw with
      | some address => pure address
      | none => throw (.memory "ambiguous address window")
    if alignment = 0 ∨ raw.toNat % alignment ≠ 0 ∨ address.offset.toNat % alignment ≠ 0 then
      throw (.memory "misaligned memory access")
    else
      if hbound : address.offset.toNat + value.size ≤ 2^64 then
        let footprint : Footprint :=
          ⟨address.space, address.offset, value.size, value.positive, hbound⟩
        if environment.addressing.footprintMatches thread space raw footprint then
          if ∀ i : Fin value.size, (environment.layout (footprint.byteAt i)).isSome then
            return ⟨footprint, value.bytes⟩
          else throw (.memory "unallocated memory byte")
        else throw (.memory "access crosses address-space window")
      else throw (.memory "memory access wraps address space")

def emitMemory (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (operation : MemoryOperation SymbolicByte) : MachineState :=
  { s with events := s.events ++ [
      { origin := .program ⟨geometry.threadId thread, s.instruction, 0, 0⟩
        kind := .memory operation }] }

/-- A load queries the oracle and emits read bytes. It does not read a mutable
global heap or sequentially execute other GPU threads. -/
noncomputable def evalLoad (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (load : ScalarLoad) : Except MachineFault MachineState := by
  classical
  exact do
    let raw ← s.memoryPointer geometry thread load.address
    let result ← (readOracle oracle s.query >>= requireType load.type).mapError (fun _ => .oracleType)
    let encoded ← match encodeMemoryValue load.type result with
      | some bytes => pure bytes
      | none => throw .oracleType
    if encoded.size > 8 then
      throw (.memory "wide/vector load requires scalar decomposition")
    if load.attributes.proxy != .generic then
      throw (.memory "ordinary load requires generic proxy")
    let access ← makeMemoryAccess environment (geometry.threadId thread) load.space raw encoded
    if !ordinaryMemorySemanticsIn load.attributes.semantics access.footprint.space then
      throw (.memory "load semantics are illegal for resolved state space")
    let operation : MemoryOperation SymbolicByte :=
      { issuer := .gpuThread (geometry.threadId thread)
        kind := .load
        attributes := load.attributes
        read := some access
        write := none }
    if operation.wellFormed then
      let state := (s.emitMemory geometry thread operation).advance
      return ({ state with query := s.query + 1 }).write load.dst result
    else throw (.memory "illegal load semantics or scope")

noncomputable def evalStore (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (store : ScalarStore) : Except MachineFault MachineState := by
  classical
  exact do
    let raw ← s.memoryPointer geometry thread store.address
    let value ← requireType store.type (← s.operand geometry thread store.value)
    let encoded ← match encodeMemoryValue store.type value with
      | some bytes => pure bytes
      | none => throw .operandType
    if encoded.size > 8 then
      throw (.memory "wide/vector store requires scalar decomposition")
    if store.attributes.proxy != .generic then
      throw (.memory "ordinary store requires generic proxy")
    if store.space = .constant ∨ store.space = .param then
      throw (.memory "entry parameters and constant state space are read-only")
    let access ← makeMemoryAccess environment (geometry.threadId thread) store.space raw encoded
    if !ordinaryStoreWritable access.footprint.space then
      throw (.memory "resolved store destination is read-only")
    if !ordinaryMemorySemanticsIn store.attributes.semantics access.footprint.space then
      throw (.memory "store semantics are illegal for resolved state space")
    let operation : MemoryOperation SymbolicByte :=
      { issuer := .gpuThread (geometry.threadId thread)
        kind := .store
        attributes := store.attributes
        read := none
        write := some access }
    if operation.wellFormed then
      return (s.emitMemory geometry thread operation).advance
    else throw (.memory "illegal store semantics or scope")

end MachineState
end PTX.Model
