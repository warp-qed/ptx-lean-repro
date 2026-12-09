import Common.PTX.Semantics.Memory
import Common.PTX.Semantics.MmaMachine
import Common.PTX.Base.Layouts.WgmmaLayout
import Common.PTX.Base.Layouts.WgmmaOperandMap

namespace PTX.Model
namespace MachineState

/-- The register form of scale-d is a predicate, while immediate literals are
zero/one. An arbitrary integer register is not silently treated as a predicate. -/
def wgmmaScaleD (s : MachineState) : Operand → Except MachineFault Bool
  | .register r => s.predicate ⟨r, false⟩
  | .immediate (.predicate value) => .ok value
  | .immediate (.bits _ value) =>
      if value.toNat = 0 then .ok false
      else if value.toNat = 1 then .ok true else .error .operandType
  | _ => .error .operandType

def wgmmaReadEvent (issuer : ThreadId) (instruction slot : Nat)
    (access : MemoryAccess SymbolicByte) : Event SymbolicByte :=
  { origin := .asynchronous issuer instruction 0 slot
    kind := .memory
      { issuer := .gpuThread issuer, kind := .load
        attributes := ⟨.weak, none, .async⟩
        read := some access, write := none } }

noncomputable def wgmmaSharedRead (environment : MemoryEnvironment)
    (issuer : ThreadId) (oracle : Oracle) (query : Nat) (format : FloatFormat)
    (descriptor : WgmmaDescriptor) (transpose : Bool) (mn k : Nat) :
    Except MachineFault (MemoryAccess SymbolicByte × ℝ) := do
  let value ← (readOracle oracle query >>= real format).mapError (fun _ => .oracleType)
  let raw := wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose) mn k
  let encoded : EncodedScalar :=
    ⟨format.bytes, format.bytes_positive, realBytes format value⟩
  let access ← makeMemoryAccess environment issuer .sharedCTA raw encoded
  return (access, value)

structure WgmmaAInputs where
  storage : WgmmaAStorage
  values : Fin 8 → ℝ
  events : List (Event SymbolicByte)
  query : Nat

noncomputable def readWgmmaA (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : WgmmaInstruction) : Except MachineFault WgmmaAInputs := do
  let issuer := geometry.threadId thread
  match spec.a with
  | .registers fragments =>
      let values ← traverseFin 4 (fun i => do
        let value ← s.operand geometry thread (.register (fragments i))
        packedHalf spec.format 2 value)
      return ⟨.registers fragments,
        fun i => values ⟨i.val / 2, by omega⟩ ⟨i.val % 2, by omega⟩, [], s.query⟩
  | .shared descriptorRegister transpose =>
      let raw ← bits 64 (← s.operand geometry thread (.register descriptorRegister))
      let descriptor : WgmmaDescriptor := ⟨raw⟩
      let reads ← traverseFin 8 (fun i => do
        let position := wgmma64A (wgmmaThreadLane issuer) i
        wgmmaSharedRead environment issuer oracle (s.query + i.val)
          spec.format descriptor transpose position.row.val position.column.val)
      let events := (List.finRange 8).map (fun i =>
        wgmmaReadEvent issuer s.instruction i.val (reads i).1)
      return ⟨.shared descriptor transpose, fun i => (reads i).2, events, s.query + 8⟩

/-- Oracle D values are written symbolically at issue, as in the paper.
Using them early cannot establish GEMM: the global protocol constrains them
only when the required register and completion synchronization is present.
This backend does not assert the matrix-product result. -/
noncomputable def evalWgmma (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (environment : MemoryEnvironment)
    (oracle : Oracle) (spec : WgmmaInstruction) : Except MachineFault MachineState := do
  if !spec.format.isHalf then
    throw (.memory "this wgmma.m64nNk16 backend requires f16 or bf16 inputs")
  if ¬ ((List.finRange spec.n.accumulators).map spec.destination).Nodup then
    throw (.memory "WGMMA destination registers must be distinct")
  let accumulate ← s.wgmmaScaleD spec.scaleD
  let a ← s.readWgmmaA geometry thread environment oracle spec
  let rawB ← bits 64 (← s.operand geometry thread (.register spec.b))
  let bDescriptor : WgmmaDescriptor := ⟨rawB⟩
  let issuer := geometry.threadId thread
  let b ← traverseFin (spec.n.val + 1) (fun i => do
    let position := wgmma64B spec.n (wgmmaThreadLane issuer) i
    wgmmaSharedRead environment issuer oracle (a.query + i.val) spec.format
      bDescriptor spec.transposeB position.column.val position.row.val)
  let c ← if accumulate then
      traverseFin spec.n.accumulators (fun i => do
        real .f32 (← s.operand geometry thread (.register (spec.destination i))))
    else pure (fun _ => (0 : ℝ))
  let outputQuery := a.query + (spec.n.val + 1)
  let d ← traverseFin spec.n.accumulators (fun i => do
    (readOracle oracle (outputQuery + i.val) >>= real .f32).mapError (fun _ => .oracleType))
  let record : WgmmaIssueRecord spec.n :=
    { pc := s.pc
      format := spec.format
      destination := spec.destination
      aStorage := a.storage
      bDescriptor := bDescriptor
      transposeB := spec.transposeB
      accumulate := accumulate
      negateA := spec.negateA
      negateB := spec.negateB
      a := a.values
      b := fun i => (b i).2
      accumulator := c
      result := d }
  let operation : Event SymbolicByte :=
    { origin := .program ⟨issuer, s.instruction, 0, 0⟩
      kind := .wgmmaIssue spec.n record }
  let issue : Event SymbolicByte :=
    { origin := .program ⟨issuer, s.instruction, 1, 0⟩
      kind := .asyncIssue ⟨⟨issuer, s.instruction, 0⟩, .group .wgmma⟩ }
  let bEvents := (List.finRange (spec.n.val + 1)).map (fun i =>
    wgmmaReadEvent issuer s.instruction (8 + i.val) (b i).1)
  let next : MachineState :=
    { s with
      query := outputQuery + spec.n.accumulators
      events := s.events ++ [operation, issue] ++ a.events ++ bEvents }
  return (next.writeRegisters spec.n.accumulators spec.destination
    (fun i => .real .f32 (d i))).advance

end MachineState
end PTX.Model
