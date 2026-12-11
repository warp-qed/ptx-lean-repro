import Common.PTX.Execution.Machine
import Common.PTX.Semantics.Addressing
import Common.PTX.Base.ParameterInput
import Common.PTX.Base.ParameterAddress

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
  entryParameters : EntryParameterImage := fun _=>none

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
            if environment.addressing.parameterSpanCompatible thread space raw value.size then
              return ⟨footprint, value.bytes⟩
            else throw (.memory "memory access crosses immutable kernel parameter input boundary")
          else throw (.memory "unallocated memory byte")
        else throw (.memory "access crosses address-space window")
      else throw (.memory "memory access wraps address space")

def emitMemory (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (operation : MemoryOperation SymbolicByte) : MachineState :=
  { s with events := s.events ++ [
      { origin := .program ⟨geometry.threadId thread, s.instruction, 0, 0⟩
        kind := .memory operation }] }

/-- Kernel entry parameters are fixed launch input data. Ordinary memory
reads retain the original oracle-based weak-memory semantics. There is no
parameter oracle mode, missing-input fallback, or later consistency filter. -/
noncomputable def readLoadValue (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (type : ScalarType) : Except MachineFault Scalar := do
  if space=.param then
    let address←match environment.addressing.resolve thread .param raw with
      | some address=>pure address
      | none=>throw (.memory "unresolved kernel parameter address")
    match address.space with
    | .kernelParam ..=>
      match EntryParameters.readValue environment.entryParameters address type with
      | some (value,_)=>pure value
      | none=>throw (.memory "missing or malformed kernel launch parameter")
    | _=>throw (.memory "ld.param requires kernel parameter storage")
  else
    let parameter←(environment.addressing.entryParameterAddress thread space raw).mapError MachineFault.memory
    match parameter with
    | some address=>
      match EntryParameters.readValue environment.entryParameters address type with
      | some (value,_)=>pure value
      | none=>throw (.memory "missing or malformed kernel launch parameter")
    | none=>(readOracle oracle query >>= requireLoadType type).mapError (fun _=>.oracleType)

/-- Query accounting uses the common immutable-source classification.
An error here is unreachable after a successful memory read; it does not
supply bytes or make a failing read succeed. -/
def inputNextQuery (environment : MemoryEnvironment) (thread : ThreadId)
    (space : AddressSpace) (raw : BitVec 64) (query : Nat) : Nat:=
  match environment.addressing.entryParameterAddress thread space raw with
  | .ok (some _)=>query
  | _=>query+1

/-- The query cursor follows the ACTUAL immutable input source, including
 generic/global aliases of entry parameters. Computing an address does not
 consume an Oracle answer. A failed load never commits a changed cursor. -/
def loadNextQuery (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (load : ScalarLoad) : Nat:=
  if load.space=.param then s.query else
    match s.memoryPointer geometry thread load.address with
    | .error _=>s.query
    | .ok raw=>inputNextQuery environment (geometry.threadId thread) load.space raw s.query

/-- Memory-to-memory reads use the same fixed-input classification as scalar
loads. All bytes must be present; ordinary storage consumes exactly one
external byte query and immutable parameters consume none. -/
noncomputable def readMemoryBytes (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (size : Nat) (positive : 0<size) : Except MachineFault (EncodedScalar × Nat):=do
  let parameter←(environment.addressing.entryParameterAddress thread space raw).mapError MachineFault.memory
  match parameter with
  | some address=>
    match EntryParameters.readBytes environment.entryParameters address size positive with
    | some payload=>pure (payload,query)
    | none=>throw (.memory "missing kernel launch parameter bytes")
  | none=>do
    let payload←readOracleBytes oracle query size positive
    pure (payload,query+1)

theorem readMemoryBytes_ordinary (environment : MemoryEnvironment) (thread : ThreadId)
    (oracle : Oracle) (query : Nat) (space : AddressSpace) (raw : BitVec 64)
    (size : Nat) (positive : 0<size)
    (ordinary : environment.addressing.entryParameterAddress thread space raw=.ok none) :
    readMemoryBytes environment thread oracle query space raw size positive=
      (readOracleBytes oracle query size positive).map (fun payload=>(payload,query+1)):=by
  simp only [readMemoryBytes,ordinary,Except.mapError,bind,Except.bind]
  cases readOracleBytes oracle query size positive <;> rfl

/-- A write cannot modify immutable entry parameters through an advertised
 global alias. Every byte is checked, including a write that starts outside
 the parameter window. This is shared by ordinary, atomic and bulk writes. -/
def checkEntryParameterWrite (environment : MemoryEnvironment) (thread : ThreadId)
    (footprint : Footprint) : Except MachineFault Unit:=do
  match footprint.space with
  | .kernelParam ..=>throw (.memory "kernel launch parameters are read-only")
  | .global _=>
    (List.range footprint.size).forM fun i=>do
      let parameterReference←(environment.addressing.parameterAliasOfGlobal thread
        (footprint.base+BitVec.ofNat 64 i)).mapError MachineFault.memory
      match parameterReference with
      | none=>pure ()
      | some _=>throw (.memory "kernel launch parameter alias is read-only")
  | _=>pure ()

theorem readLoadValue_parameter_oracle_irrelevant (environment : MemoryEnvironment) (thread : ThreadId)
    (first second : Oracle) (firstQuery secondQuery : Nat) (raw : BitVec 64) (type : ScalarType) :
    readLoadValue environment thread first firstQuery .param raw type=
      readLoadValue environment thread second secondQuery .param raw type := rfl

#print axioms readLoadValue_parameter_oracle_irrelevant

/-- Direct entry input reads and oracle-driven ordinary reads share the
same address, scalar-footprint, event and register machinery. -/
noncomputable def evalLoad (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (load : ScalarLoad) : Except MachineFault MachineState := by
  classical
  exact do
    let raw ← s.memoryPointer geometry thread load.address
    let result ← readLoadValue environment (geometry.threadId thread) oracle s.query load.space raw load.type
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
      return ({ state with query := loadNextQuery s geometry thread environment load }).writeMemoryValue load.type load.dst result
    else throw (.memory "illegal load semantics or scope")

/-- Entire ld.param evaluation is independent of the oracle. Its real
memory event, register update, PC and instruction clock are retained. -/
theorem evalLoad_parameter_oracle_irrelevant (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment) (first second : Oracle)
    (load : ScalarLoad) (parameter : load.space=.param) :
    s.evalLoad geometry thread environment first load=s.evalLoad geometry thread environment second load := by
  rcases load with ⟨type,space,attributes,dst,address⟩
  cases parameter
  rfl

#print axioms evalLoad_parameter_oracle_irrelevant

noncomputable def evalStore (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (store : ScalarStore) : Except MachineFault MachineState := by
  classical
  exact do
    let raw ← s.memoryPointer geometry thread store.address
    let value ← requireTransferType store.type (← s.operand geometry thread store.value)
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
    checkEntryParameterWrite environment (geometry.threadId thread) access.footprint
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
