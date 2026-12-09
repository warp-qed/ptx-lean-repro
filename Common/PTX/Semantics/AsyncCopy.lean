import Common.PTX.Semantics.Memory
import Common.PTX.Syntax.AsyncTypes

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


/-- The data and issue events emitted by one cp.async. Enumeration slots
identify suboperations; they do not impose program order on async effects. -/
def cpAsyncEvents (issuer : ThreadId) (instruction : Nat)
    (source : Option (MemoryAccess SymbolicByte))
    (destination : MemoryAccess SymbolicByte) : List (Event SymbolicByte) :=
  let attributes : MemoryAttributes := ⟨.weak,none,.generic⟩
  let reads := match source with
    | none => []
    | some access =>
      [{ origin := .asynchronous issuer instruction 0 0
         kind := .memory ⟨.gpuThread issuer,.load,attributes,some access,none⟩ }]
  [{ origin := .program ⟨issuer,instruction,0,0⟩
     kind := .asyncIssue ⟨⟨issuer,instruction,0⟩,.group .copy⟩ }] ++ reads ++
    [{ origin := .asynchronous issuer instruction 0 1
       kind := .memory ⟨.gpuThread issuer,.store,attributes,none,some destination⟩ }]

theorem cpAsyncEvents_issue (issuer : ThreadId) (instruction : Nat)
    (source : Option (MemoryAccess SymbolicByte))
    (destination : MemoryAccess SymbolicByte) :
    (cpAsyncEvents issuer instruction source destination)[0]? =
      some ⟨.program ⟨issuer,instruction,0,0⟩,
        .asyncIssue ⟨⟨issuer,instruction,0⟩,.group .copy⟩⟩ := by
  cases source <;> rfl

theorem cpAsyncEvents_write (issuer : ThreadId) (instruction : Nat)
    (source : Option (MemoryAccess SymbolicByte))
    (destination : MemoryAccess SymbolicByte) :
    (cpAsyncEvents issuer instruction source destination)[1 + source.toList.length]? =
      some ⟨.asynchronous issuer instruction 0 1,
        .memory ⟨.gpuThread issuer,.store,⟨.weak,none,.generic⟩,none,some destination⟩⟩ := by
  cases source <;> rfl

theorem cpAsyncEvents_read (issuer : ThreadId) (instruction : Nat)
    (source destination : MemoryAccess SymbolicByte) :
    (cpAsyncEvents issuer instruction (some source) destination)[1]? =
      some ⟨.asynchronous issuer instruction 0 0,
        .memory ⟨.gpuThread issuer,.load,⟨.weak,none,.generic⟩,some source,none⟩⟩ := rfl

theorem cpAsyncEvents_size (issuer : ThreadId) (instruction : Nat)
    (source : Option (MemoryAccess SymbolicByte))
    (destination : MemoryAccess SymbolicByte) :
    (cpAsyncEvents issuer instruction source destination).length =
      2 + source.toList.length := by cases source <;> rfl

namespace MachineState

def cpAsyncSourceCount (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : CpAsyncInstruction) :
    Except MachineFault Nat := do
  match spec.extent with
  | .full => pure spec.size.bytes
  | .bytes operand =>
      let value ← bits 32 (← s.operand geometry thread operand)
      pure value.toNat
  | .ignore predicate =>
      let ignore ← s.predicate predicate
      pure (if ignore then 0 else spec.size.bytes)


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
  let count ← s.cpAsyncSourceCount geometry thread spec
  if count > spec.size.bytes then
    throw (.memory "cp.async source extent exceeds copy size")
  let (sourceAccess, destinationPayload, query) ←
    if hcount : 0 < count then
      let (encoded,nextQuery) ← readMemoryBytes environment (geometry.threadId thread) oracle s.query
        .global source count hcount
      let access ← makeMemoryAccess environment (geometry.threadId thread)
        .global source encoded spec.size.bytes
      let padded : EncodedScalar :=
        ⟨spec.size.bytes, spec.size.positive, paddedBytes encoded.bytes spec.size.bytes⟩
      pure (some access, padded, nextQuery)
    else
      let zeros : EncodedScalar :=
        ⟨spec.size.bytes, spec.size.positive, fun _ => .bits 0⟩
      pure (none, zeros, s.query)
  let destinationAccess ← makeMemoryAccess environment (geometry.threadId thread)
    .sharedCTA destination destinationPayload spec.size.bytes
  let next : MachineState :=
    { s with query := query, events := s.events ++
        cpAsyncEvents (geometry.threadId thread) s.instruction sourceAccess destinationAccess }
  return next.advance


/-- A successful nonempty source copy transports its actual fixed-input or
Oracle bytes and uses the returned query cursor, retaining the actual
issue/data identities. Premises discharge operand/address validation only;
no memory consistency, result specification or heap schedule is assumed. -/
theorem evalCpAsync_nonempty_input (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (count : Nat) (positive : 0 < count)
    (payload : EncodedScalar) (read write : MemoryAccess SymbolicByte) (nextQuery : Nat)
    (hcache : (spec.cache == .global && spec.size != .b16) = false)
    (hsource : s.memoryPointer geometry thread spec.source = .ok source)
    (hdestination : s.memoryPointer geometry thread spec.destination = .ok destination)
    (hcount : s.cpAsyncSourceCount geometry thread spec = .ok count)
    (hbound : count ≤ spec.size.bytes)
    (hinput : readMemoryBytes environment (geometry.threadId thread) oracle s.query
      .global source count positive = .ok (payload,nextQuery))
    (hread : makeMemoryAccess environment (geometry.threadId thread)
      .global source payload spec.size.bytes = .ok read)
    (hwrite : makeMemoryAccess environment (geometry.threadId thread)
      .sharedCTA destination
      ⟨spec.size.bytes,spec.size.positive,paddedBytes payload.bytes spec.size.bytes⟩
      spec.size.bytes = .ok write) :
    s.evalCpAsync geometry thread environment oracle spec =
      .ok ({s with query := nextQuery,events := s.events ++
        cpAsyncEvents (geometry.threadId thread) s.instruction (some read) write}.advance) := by
  simp [evalCpAsync,hcache,hsource,hdestination,hcount,Nat.not_lt.mpr hbound,
    positive,hinput,hread,hwrite,bind,pure,Except.bind,Except.pure]

/-- A successful nonempty source copy transports the exact oracle bytes,
zero-pads the remaining destination, consumes one query and emits the actual
issue/data identities. Premises discharge operand/address validation only;
no memory consistency, result specification or heap schedule is assumed. -/
theorem evalCpAsync_nonempty (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (count : Nat) (positive : 0 < count)
    (payload : EncodedScalar) (read write : MemoryAccess SymbolicByte)
    (hcache : (spec.cache == .global && spec.size != .b16) = false)
    (hsource : s.memoryPointer geometry thread spec.source = .ok source)
    (hdestination : s.memoryPointer geometry thread spec.destination = .ok destination)
    (hcount : s.cpAsyncSourceCount geometry thread spec = .ok count)
    (hbound : count ≤ spec.size.bytes)
    (ordinary : environment.addressing.entryParameterAddress (geometry.threadId thread) .global source=.ok none)
    (horacle : readOracleBytes oracle s.query count positive = .ok payload)
    (hread : makeMemoryAccess environment (geometry.threadId thread)
      .global source payload spec.size.bytes = .ok read)
    (hwrite : makeMemoryAccess environment (geometry.threadId thread)
      .sharedCTA destination
      ⟨spec.size.bytes,spec.size.positive,paddedBytes payload.bytes spec.size.bytes⟩
      spec.size.bytes = .ok write) :
    s.evalCpAsync geometry thread environment oracle spec =
      .ok ({s with query := s.query + 1,events := s.events ++
        cpAsyncEvents (geometry.threadId thread) s.instruction (some read) write}.advance) := by
  apply evalCpAsync_nonempty_input s geometry thread environment oracle spec source destination count
    positive payload read write (s.query+1) hcache hsource hdestination hcount hbound ?_ hread hwrite
  rw [readMemoryBytes_ordinary environment (geometry.threadId thread) oracle s.query .global source count positive ordinary,horacle]
  rfl

/-- Zero-byte/ignored source accesses require no oracle answer and emit no
source read. In particular they cannot fabricate a read or consume a query
for an invalid source-memory address. The destination still must be valid. -/
theorem evalCpAsync_zero_source (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : CpAsyncInstruction)
    (source destination : BitVec 64) (write : MemoryAccess SymbolicByte)
    (hcache : (spec.cache == .global && spec.size != .b16) = false)
    (hsource : s.memoryPointer geometry thread spec.source = .ok source)
    (hdestination : s.memoryPointer geometry thread spec.destination = .ok destination)
    (hcount : s.cpAsyncSourceCount geometry thread spec = .ok 0)
    (hwrite : makeMemoryAccess environment (geometry.threadId thread)
      .sharedCTA destination ⟨spec.size.bytes,spec.size.positive,fun _ => .bits 0⟩
      spec.size.bytes = .ok write) :
    s.evalCpAsync geometry thread environment oracle spec =
      .ok ({s with events := s.events ++
        cpAsyncEvents (geometry.threadId thread) s.instruction none write}.advance) := by
  simp only [evalCpAsync,hcache,hsource,hdestination,hcount,
    Bool.false_eq_true,↓reduceIte,bind,pure,Except.bind,Except.pure]
  simp only [Nat.not_lt_zero,↓reduceIte]
  rw [hwrite]
  rfl


theorem cpAsyncSourceCount_ignore_true (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : CpAsyncInstruction)
    (predicate : PredicateOperand) (h : s.predicate predicate = .ok true) :
    s.cpAsyncSourceCount geometry thread { spec with extent := .ignore predicate } = .ok 0 := by
  simp [cpAsyncSourceCount,h,bind,pure,Except.bind,Except.pure]

theorem cpAsyncSourceCount_ignore_false (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : CpAsyncInstruction)
    (predicate : PredicateOperand) (h : s.predicate predicate = .ok false) :
    s.cpAsyncSourceCount geometry thread { spec with extent := .ignore predicate } =
      .ok spec.size.bytes := by
  simp [cpAsyncSourceCount,h,bind,pure,Except.bind,Except.pure]

/-- No address-validity assumption is needed to show oracle independence:
an ignored source either fails an ordinary validation or emits only zeros. -/
theorem evalCpAsync_zero_oracle_independent (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (left right : Oracle) (spec : CpAsyncInstruction)
    (hcount : s.cpAsyncSourceCount geometry thread spec = .ok 0) :
    s.evalCpAsync geometry thread environment left spec =
      s.evalCpAsync geometry thread environment right spec := by
  simp [evalCpAsync,hcount,bind,pure,Except.bind,Except.pure]

end MachineState
end PTX.Model
