import Common.PTX.Semantics.Memory
import Common.PTX.Semantics.MmaMachine

namespace PTX.Model

/-- The m8n8.b16 forms used for half/bfloat matrix operands. format records
the symbolic floating interpretation; it does not convert IEEE bit fields. -/
structure LdMatrixInstruction where
  count : LdMatrixCount
  transpose : Bool
  format : FloatFormat
  space : AddressSpace
  address : MemoryOperand
  destination : Fin count.registers → Register
  /-- sm_75 requires a valid shared address in every lane, including lanes
  that do not supply a row. Modern targets require only the actual suppliers.
  Whole-module decoding derives this flag from the declared target. -/
  checkAllLaneAddresses : Bool := false

namespace MachineState

/-- Validate the otherwise unused address operands required on sm_75.
This emits no memory operation, reads no bytes and consumes no Oracle query.
Supplier alignment and all actual scalar reads remain checked below. -/
def checkLdMatrixAllLaneAddress (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (spec : LdMatrixInstruction) : Except MachineFault Unit := do
  if spec.checkAllLaneAddresses then
    let raw ← s.memoryPointer geometry thread spec.address
    let row ← match environment.addressing.resolve (geometry.threadId thread) spec.space raw with
      | some row => pure row
      | none => throw (.memory "unresolved ldmatrix all-lane address")
    if row.space != .shared (geometry.threadId thread).cta then
      throw (.memory "ldmatrix all-lane address must belong to the executing CTA")
    if (environment.layout row).isNone then
      throw (.memory "unallocated ldmatrix all-lane address")


noncomputable def evalLdMatrix (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : LdMatrixInstruction) : Except MachineFault MachineState := do
  checkLdMatrixAllLaneAddress s geometry thread environment spec
  if !spec.format.isHalf then throw (.memory "m8n8 half-word interpretation requires f16/bf16")
  if spec.space != .generic && spec.space != .sharedCTA then
    throw (.memory "ldmatrix requires shared::cta or generic shared addressing")
  if ¬ ((List.finRange spec.count.registers).map spec.destination).Nodup then
    throw (.memory "ldmatrix destination registers must be distinct")
  let issuer := geometry.threadId thread
  let raw ← s.memoryPointer geometry thread spec.address
  let address := environment.addressing.resolve issuer spec.space raw
  if issuer.lane.val < 8 * spec.count.registers then
    let row ← match address with
      | some row => pure row
      | none => throw (.memory "ambiguous ldmatrix row address")
    if row.space != .shared issuer.cta then
      throw (.memory "ldmatrix row must belong to the executing CTA")
    if raw.toNat % 16 != 0 || row.offset.toNat % 16 != 0 then
      throw (.memory "ldmatrix m8n8 row requires 16-byte alignment")
  let order ← readEventOrder oracle s.query (2 * spec.count.registers)
  let values ← traverseFin spec.count.registers (fun i => do
    let value ← readOracle oracle (s.query + 1 + i.val)
    (packedHalf spec.format 2 value).mapError (fun _ => .oracleType))
  let accesses ← traverseFin (2 * spec.count.registers) (fun i => do
    let matrix : Fin spec.count.registers := ⟨i.val / 2, by omega⟩
    let half : Fin 2 := ⟨i.val % 2, by omega⟩
    let selection := ldMatrixSelection spec.count spec.transpose issuer.lane matrix half
    let baseValue ← readOracle oracle (s.query + 1 + spec.count.registers + i.val)
    let base ← (pointerBits baseValue).mapError (fun _ => .oracleType)
    let pointer := base + BitVec.ofNat 64 (2 * selection.column.val)
    let payload : EncodedScalar :=
      ⟨spec.format.bytes, spec.format.bytes_positive,
        realBytes spec.format (values matrix half)⟩
    let access ← makeMemoryAccess environment issuer spec.space pointer payload
    if access.footprint.space != .shared issuer.cta then
      throw (.memory "ldmatrix data must belong to the executing CTA")
    return access)
  let record : LdMatrixRecord :=
    { pc := s.pc
      count := spec.count
      transpose := spec.transpose
      format := spec.format
      address := address
      source := fun i => ⟨(accesses i).footprint.space, (accesses i).footprint.base⟩
      values := values }
  let control : Event SymbolicByte :=
    { origin := .program ⟨issuer, s.instruction, 0, 0⟩
      kind := .ldMatrix record }
  let reads : List (Event SymbolicByte) :=
    (List.finRange (2 * spec.count.registers)).map (fun i =>
      { origin := .program ⟨issuer, s.instruction, i.val + 1, (order.rank i).val + 1⟩
        kind := .memory
          { issuer := .gpuThread issuer
            kind := .load
            attributes := ⟨.weak, none, .generic⟩
            read := some (accesses i)
            write := none } })
  let next : MachineState :=
    { s with
      query := s.query + 1 + 3 * spec.count.registers
      events := s.events ++ [control] ++ reads }
  return (next.writeRegisters spec.count.registers spec.destination
    (fun i => .packedReal spec.format 2 (values i))).advance

end MachineState
end PTX.Model
