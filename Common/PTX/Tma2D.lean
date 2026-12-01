import Common.PTX.BulkCopy

namespace PTX.Model

/-- 2D noninterleaved .tile, zero OOB fill, cta_group::1. Other tensor modes
are not accepted by this instruction constructor/lowering coverage. -/
structure Tma2DInstruction where
  tensorMap : MemoryOperand
  x : Operand
  y : Operand
  destination : MemoryOperand
  destinationSpace : AddressSpace
  barrier : MemoryOperand
  barrierSpace : AddressSpace
  cachePolicy : Option Operand

namespace MachineState

def readTensorMap2D (oracle : Oracle) (query : Nat) : Except MachineFault TensorMap2D :=
  match oracle query with
  | .tensorMap2D map => .ok map
  | _ => .error .oracleType

/-- An abstract opaque-map read is still a 128-byte tensormap-proxy event.
Host byte encoding correspondence is separate from these mathematical bytes. -/
noncomputable def tensorMapRead (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : Tma2DInstruction) (map : TensorMap2D) :
    Except MachineFault (Event SymbolicByte) := do
  let raw ← s.memoryPointer geometry thread spec.tensorMap
  let encoded : EncodedScalar :=
    ⟨128, by decide, fun i => .tensorMapFragment map i⟩
  let access ← makeMemoryAccess environment (geometry.threadId thread) .generic raw encoded 64
  match access.footprint.space with
  | .global _ | .constant _ | .kernelParam .. => pure ()
  | _ => throw (.memory "tensor-map object must reside in global/constant/kernel-param storage")
  let issuer := geometry.threadId thread
  let event : Event SymbolicByte :=
    { origin := .asynchronous issuer s.instruction 1 0
      kind := .memory
        { issuer := .gpuThread issuer, kind := .load
          attributes := ⟨.weak, none, .tensormap⟩
          read := some access, write := none } }
  return event

/-- Element reads retain source padding and traversal; OOB elements have no
source event/query and their destination bytes are zero. Event slot indices
are identities, not a fixed order among independent TMA elements. -/
noncomputable def tma2DElements (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) (map : TensorMap2D)
    (x y : Int) (destination : BitVec 64) :
    Except MachineFault (Nat × List (Event SymbolicByte)) := do
  let issuer := geometry.threadId thread
  let attributes : MemoryAttributes := ⟨.weak, none, .async⟩
  let (query, reversed) ← (List.range map.elements).foldlM
    (fun (acc : Nat × List (List (Event SymbolicByte))) element => do
      let (query, reversed) := acc
      let column := element % map.boxWidth
      let row := element / map.boxWidth
      let (payload, sourceEvents, nextQuery) ←
        match map.sourceByte x y column row with
        | none =>
            let zeros : EncodedScalar :=
              ⟨map.element.bytes, map.element.bytes_positive, fun _ => .bits 0⟩
            pure (zeros, [], query)
        | some address =>
            if address + map.element.bytes > 2^64 then
              throw (.memory "TMA source byte range overflows")
            let payload ← readOracleBytes oracle query map.element.bytes map.element.bytes_positive
            let access ← makeMemoryAccess environment issuer .global
              (BitVec.ofNat 64 address) payload
            let event : Event SymbolicByte :=
              { origin := .asynchronous issuer s.instruction 0 (2 * element + 1)
                kind := .memory
                  { issuer := .gpuThread issuer, kind := .load, attributes := attributes
                    read := some access, write := none } }
            pure (payload, [event], query + 1)
      if destination.toNat + element * map.element.bytes + map.element.bytes > 2^64 then
        throw (.memory "TMA logical shared byte range overflows")
      let access ← makeMemoryAccess environment issuer spec.destinationSpace
        (map.sharedByte destination element) payload
      let write : Event SymbolicByte :=
        { origin := .asynchronous issuer s.instruction 0 (2 * element + 2)
          kind := .memory
            { issuer := .gpuThread issuer, kind := .store, attributes := attributes
              read := none, write := some access } }
      return (nextQuery, (sourceEvents ++ [write]) :: reversed))
    (s.query + 1, [])
  return (query, reversed.reverse.flatten)

noncomputable def evalTma2D (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : Tma2DInstruction) : Except MachineFault MachineState := do
  let map ← readTensorMap2D oracle s.query
  if !map.element.transportSupported then
    throw (.memory "TMA format conversion/FTZ transport is not implemented")
  if !decide map.valid then throw (.memory "invalid 2D tiled tensor-map properties")
  let x ← bits 32 (← s.operand geometry thread spec.x)
  let y ← bits 32 (← s.operand geometry thread spec.y)
  if x.toInt % (16 / map.element.bytes) != 0 then
    throw (.memory "TMA box origin must be aligned to 16 global bytes")
  if spec.destinationSpace != .sharedCTA && spec.destinationSpace != .sharedCluster then
    throw (.memory "incoming TMA destination requires shared CTA/cluster space")
  if spec.barrierSpace != .generic && spec.barrierSpace != .sharedCTA &&
      spec.barrierSpace != .sharedCluster then
    throw (.memory "TMA mbarrier requires shared memory")
  let issuer := geometry.threadId thread
  let destination ← s.memoryPointer geometry thread spec.destination
  if destination.toNat % 128 != 0 then
    throw (.memory "TMA destination requires 128-byte alignment")
  let resolved ← match environment.addressing.resolve issuer spec.destinationSpace destination with
    | some address => pure address
    | none => throw (.memory "ambiguous TMA shared address")
  match resolved.space with
  | .shared owner =>
      if owner.cluster != issuer.cta.cluster then
        throw (.memory "TMA destination lies outside the issuing cluster")
      if spec.destinationSpace == .sharedCTA && owner != issuer.cta then
        throw (.memory "shared::cta TMA destination is not local")
  | _ => throw (.memory "TMA destination is not shared storage")
  let check : MBarrierInstruction :=
    ⟨spec.barrierSpace, spec.barrier, .release, .cluster,
      .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩
  let barrier ← s.mbarrierAddress geometry thread environment check
  if barrier.space != resolved.space then
    throw (.memory "cta_group::1 TMA destination and mbarrier must belong to the same CTA")
  let _ ← spec.cachePolicy.mapM fun policy => do
    bits 64 (← s.operand geometry thread policy)
  let descriptorRead ← s.tensorMapRead geometry thread environment spec map
  let (query, effects) ← s.tma2DElements geometry thread environment oracle spec map
    x.toInt y.toInt destination
  /- A single PTX instruction starts two logical suboperations: its descriptor
     read can be completed by a bulk group, while data uses complete-tx. Agent
     identities separate those completion domains without adding a po edge. -/
  let dataIssue : Event SymbolicByte :=
    { origin := .program ⟨issuer, s.instruction, 0, 0⟩
      kind := .asyncIssue ⟨⟨issuer, s.instruction, 0⟩,
        .mbarrier barrier map.transferBytes⟩ }
  let descriptorIssue : Event SymbolicByte :=
    { origin := .program ⟨issuer, s.instruction, 1, 0⟩
      kind := .asyncIssue ⟨⟨issuer, s.instruction, 1⟩, .group .bulkCopy⟩ }
  let complete : Event SymbolicByte :=
    { origin := .asynchronous issuer s.instruction 0 (2 * map.elements + 1)
      kind := .mbarrier ⟨barrier, .release, .cluster,
        .update (.completeTx map.transferBytes) none⟩ }
  let next : MachineState :=
    { s with
      query := query
      events := s.events ++ [dataIssue, descriptorIssue, descriptorRead] ++ effects ++ [complete] }
  return next.advance

end MachineState
end PTX.Model
