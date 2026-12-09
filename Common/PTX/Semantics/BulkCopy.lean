import Common.PTX.Semantics.Memory
import Common.PTX.Syntax.AsyncTypes
import Common.PTX.Semantics.MBarrierMachine

namespace PTX.Model

/-- Non-tensor, non-multicast bulk copy routes from PTX ISA 9.4 §9.7.10.28.4.1.
Tensor-map addressing, OOB suppression, byte masks and report-on forms have
separate semantics and are not silently accepted by this instruction type. -/
inductive BulkCopyRoute where
  | globalToCTA | globalToCluster | ctaToCluster | ctaToGlobal
  deriving DecidableEq, Repr

def BulkCopyRoute.source : BulkCopyRoute → AddressSpace
  | .globalToCTA | .globalToCluster => .global
  | .ctaToCluster | .ctaToGlobal => .sharedCTA

def BulkCopyRoute.destination : BulkCopyRoute → AddressSpace
  | .globalToCTA => .sharedCTA
  | .globalToCluster | .ctaToCluster => .sharedCluster
  | .ctaToGlobal => .global

inductive BulkCopySemantics where
  | weak
  | relaxed (scope : Scope)
  deriving DecidableEq, Repr

def BulkCopySemantics.attributes : BulkCopySemantics → MemoryAttributes
  | .weak => ⟨.weak, none, .async⟩
  | .relaxed scope => ⟨.relaxed, some scope, .async⟩

structure BulkCopyInstruction where
  route : BulkCopyRoute
  semantics : BulkCopySemantics
  source : MemoryOperand
  destination : MemoryOperand
  size : Operand
  barrier : Option (AddressSpace × MemoryOperand)
  cachePolicy : Option Operand

namespace MachineState


noncomputable def bulkCopyChunk (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction)
    (source destination : BitVec 64) (chunk : Nat) (firstQuery : Nat := s.query+chunk) :
    Except MachineFault (List (Event SymbolicByte)) := do
  let issuer := geometry.threadId thread
  let attributes := spec.semantics.attributes
  let (payload,_) ← readMemoryBytes environment issuer oracle firstQuery spec.route.source
    (source + BitVec.ofNat 64 (16 * chunk)) 16 (by decide)
  let sourceAccess ← makeMemoryAccess environment issuer spec.route.source
    (source + BitVec.ofNat 64 (16 * chunk)) payload 16
  let destinationAccess ← makeMemoryAccess environment issuer spec.route.destination
    (destination + BitVec.ofNat 64 (16 * chunk)) payload 16
  checkEntryParameterWrite environment issuer destinationAccess.footprint
  if spec.route == .ctaToCluster then
    match destinationAccess.footprint.space with
    | .shared owner =>
        if owner == issuer.cta then
          throw (.memory "shared::cta to shared::cluster bulk copy must target another CTA")
    | _ => throw (.memory "bulk copy cluster destination requires shared memory")
  for access in [sourceAccess, destinationAccess] do
    match access.footprint.space with
    | .shared owner =>
        if owner.cluster != issuer.cta.cluster then
          throw (.memory "bulk copy shared target lies outside the issuing cluster")
    | _ => pure ()
  let read : Event SymbolicByte :=
    { origin := .asynchronous issuer s.instruction 0 (2 * chunk)
      kind := .memory
        { issuer := .gpuThread issuer, kind := .load, attributes := attributes
          read := some sourceAccess, write := none } }
  let write : Event SymbolicByte :=
    { origin := .asynchronous issuer s.instruction 0 (2 * chunk + 1)
      kind := .memory
        { issuer := .gpuThread issuer, kind := .store, attributes := attributes
          read := none, write := some destinationAccess } }
  return [read, write]

/-- Query names depend only on fixed launch address metadata, not payloads.
This linear pure pass preserves the original independent mapM event assembly;
it does not order asynchronous chunks or sample an execution schedule. -/
def bulkCopyQueryPlan (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : BulkCopyInstruction) (source : BitVec 64) (chunks : Nat) :
    Nat × List (Nat × Nat):=
  let (query,reversed):=(List.range chunks).foldl (fun (query,reversed) chunk=>
    (inputNextQuery environment (geometry.threadId thread) spec.route.source
      (source+BitVec.ofNat 64 (16*chunk)) query,(chunk,query)::reversed)) (s.query,[])
  (query,reversed.reverse)

/-- Each b128 element transports the actual source bytes. The query plan
handles both immutable and ordinary source chunks without changing their
identities, transfer sizes or completion semantics. -/
noncomputable def bulkCopyChunks (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction)
    (source destination : BitVec 64) (chunks : Nat) :
    Except MachineFault (Nat × List (Event SymbolicByte)) := do
  let plan:=s.bulkCopyQueryPlan geometry thread environment spec source chunks
  let pieces←plan.2.mapM fun (chunk,query)=>
    s.bulkCopyChunk geometry thread environment oracle spec source destination chunk query
  return (plan.1,pieces.flatten)

/-- The implicit complete-tx is an asynchronous object-control event, not an
ordinary instruction and not a memory effect in the issuer's po. Its count is
the actual transfer size. The completion protocol must bind it to this issue
and the mbarrier history; no data-to-control transitive BC edge is introduced. -/
noncomputable def evalBulkCopy (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : BulkCopyInstruction) : Except MachineFault MachineState := do
  let size ← s.uint32Operand geometry thread spec.size
  if size % 16 != 0 then throw (.memory "bulk copy size must be a multiple of 16 bytes")
  let source ← s.memoryPointer geometry thread spec.source
  let destination ← s.memoryPointer geometry thread spec.destination
  if source.toNat % 16 != 0 || destination.toNat % 16 != 0 then
    throw (.memory "bulk copy source and destination require 16-byte alignment")
  if source.toNat + size > 2^64 || destination.toNat + size > 2^64 then
    throw (.memory "bulk copy address range overflows")
  if let .relaxed scope := spec.semantics then
    if spec.route == .ctaToCluster && scope != .cta && scope != .cluster then
      throw (.memory "shared-to-shared relaxed bulk copy only supports cta/cluster scopes")
  let _ ← spec.cachePolicy.mapM fun policy => do
    if spec.route == .ctaToCluster then
      throw (.memory "bulk copy cache hint requires a global endpoint")
    bits 64 (← s.operand geometry thread policy)
  let issuer := geometry.threadId thread
  let chunks := size / 16
  let (query,effects) ← s.bulkCopyChunks geometry thread environment oracle spec source destination chunks
  let (completion, completionEvents) ←
    if spec.route == .ctaToGlobal then
      if spec.barrier.isSome then throw (.memory "bulk-group copy has no mbarrier operand")
      pure (AsyncCompletion.group .bulkCopy, [])
    else
      let (space, address) ← match spec.barrier with
        | some pair => pure pair
        | none => throw (.memory "incoming bulk copy requires an mbarrier operand")
      if space != .sharedCTA && space != .sharedCluster && space != .generic then
        throw (.memory "bulk copy mbarrier must address shared memory")
      let check : MBarrierInstruction :=
        ⟨space, address, .release, .cluster, .completeTx spec.size⟩
      let barrier ← s.mbarrierAddress geometry thread environment check
      match barrier.space with
      | .shared owner =>
          if owner.cluster != issuer.cta.cluster then
            throw (.memory "bulk copy mbarrier lies outside the issuing cluster")
      | _ => throw (.memory "bulk copy mbarrier must reside in shared memory")
      let event : Event SymbolicByte :=
        { origin := .asynchronous issuer s.instruction 0 (2 * chunks)
          kind := .mbarrier ⟨barrier, .release, .cluster,
            .update (.completeTx size) none⟩ }
      pure (AsyncCompletion.mbarrier barrier size, [event])
  let issue : Event SymbolicByte :=
    { origin := .program ⟨issuer, s.instruction, 0, 0⟩
      kind := .asyncIssue ⟨⟨issuer, s.instruction, 0⟩, completion⟩ }
  let next : MachineState :=
    { s with
      query := query
      events := s.events ++ [issue] ++ effects ++ completionEvents }
  return next.advance

end MachineState
end PTX.Model
