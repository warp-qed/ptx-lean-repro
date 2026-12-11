import Common.PTX.Semantics.Atomic
import Common.PTX.Semantics.CvtaParam
import Common.PTX.Semantics.AddressConversion
import Common.PTX.Semantics.RealConversion
import Common.PTX.Semantics.ProxyFenceMachine
import Common.PTX.Semantics.Shuffle
import Common.PTX.Semantics.MBarrierMachine
import Common.PTX.Semantics.AsyncCopy
import Common.PTX.Semantics.BulkCopy
import Common.PTX.Semantics.CopyMBarrier
import Common.PTX.Semantics.TensorMapReplace
import Common.PTX.Semantics.Tma2D
import Common.PTX.Semantics.WgmmaMachine
import Common.PTX.Semantics.MmaMachine
import Common.PTX.Semantics.LdMatrixMachine
import Common.PTX.Semantics.VectorMemory
import Common.PTX.Execution.RegisterMemory

namespace PTX.Model

inductive BarrierMode where
  | sync | arrive
  deriving DecidableEq, Repr

/-- Resource/count are PTX operands, so their values can depend on prior loads.
The aligned flag is retained for the construct/UB validation layer. -/
structure BarrierInstruction where
  mode : BarrierMode
  resource : Operand
  count : Option Operand
  aligned : Bool

/-- Implemented instruction forms share one dispatch and one predicate check.
This vocabulary is extended with the collective and async forms in their
respective modules; it is not a claim of full instruction coverage. -/
inductive Opcode where
  | scalar (opcode : ScalarOpcode)
  | cvtaParam (spec : CvtaParamInstruction)
  | addressConversion (spec : AddressConversionInstruction)
  | realConversion (spec : RealConversionInstruction)
  | load (spec : ScalarLoad)
  | store (spec : ScalarStore)
  | vectorLoad (spec : VectorLoad)
  | vectorStore (spec : VectorStore)
  | registerMemory (spec : RegisterMemoryOpcode)
  | atomic (spec : ScalarAtomic)
  | shuffle (spec : ShuffleInstruction)
  | mbarrier (spec : MBarrierInstruction)
  | cpAsync (spec : CpAsyncInstruction)
  | bulkCopy (spec : BulkCopyInstruction)
  | copyMBarrier (spec : CopyMBarrierInstruction)
  | tensorMapReplace (spec : TensorMapReplaceInstruction)
  | tma2D (spec : Tma2DInstruction)
  | wgmma (spec : WgmmaInstruction)
  | mma16816 (spec : Mma16816Instruction)
  | ldMatrix (spec : LdMatrixInstruction)
  | asyncCommit (family : AsyncFamily)
  | asyncWait (wait : AsyncWait)
  | copyWaitAll
  | wgmmaFence
  | fence (semantics : FenceSemantics) (scope : Scope)
  | proxyFence (spec : ProxyFenceInstruction)
  | aliasFence
  | barrier (spec : BarrierInstruction)

structure Instruction where
  guard : Option PredicateOperand
  opcode : Opcode

namespace MachineState

def emitKinds (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (kinds : List (EventKind SymbolicByte)) : MachineState :=
  { s with events := s.events ++ kinds.zipIdx.map (fun (kind, slot) =>
      { origin := .program ⟨geometry.threadId thread, s.instruction, slot, slot⟩
        kind := kind }) }

def evalBarrier (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (spec : BarrierInstruction) :
    Except MachineFault MachineState := do
  let resource ← bits 32 (← s.operand geometry thread spec.resource)
  let count ← spec.count.mapM (fun operand => do
    let value ← bits 32 (← s.operand geometry thread operand)
    return value.toNat)
  if resource.toNat ≥ 16 then
    throw (.memory "CTA barrier resource must be in 0..15")
  if let some n := count then
    if n = 0 ∨ n % 32 ≠ 0 ∨ n > geometry.blockDim.volume then
      throw (.memory "invalid CTA barrier participant count")
  if spec.mode == .arrive && count.isNone then
    throw (.memory "barrier.arrive requires a nonzero participant count")
  let use : BarrierUse := ⟨resource.toNat, count, spec.aligned⟩
  let kinds := match spec.mode with
    | .sync => [.barrierArrive use, .barrierReturn use]
    | .arrive => [.barrierArrive use]
  return (s.emitKinds geometry thread kinds).advance

noncomputable def evalOpcode (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) :
    Opcode → Except MachineFault MachineState
  | .scalar opcode => s.evalScalar geometry thread profile oracle opcode
  | .cvtaParam spec => s.evalCvtaParam geometry thread environment spec
  | .addressConversion spec => s.evalAddressConversion geometry thread environment spec
  | .realConversion spec => s.evalRealConversion geometry thread spec
  | .load spec => s.evalLoad geometry thread environment oracle spec
  | .store spec => s.evalStore geometry thread environment spec
  | .vectorLoad spec => s.evalVectorLoad geometry thread environment oracle spec
  | .vectorStore spec => s.evalVectorStore geometry thread environment oracle spec
  | .registerMemory spec => s.evalRegisterMemory geometry thread environment oracle spec
  | .atomic spec => s.evalAtomic geometry thread environment oracle spec
  | .shuffle spec => s.evalShuffle geometry thread oracle spec
  | .mbarrier spec => s.evalMBarrier geometry thread environment oracle spec
  | .cpAsync spec => s.evalCpAsync geometry thread environment oracle spec
  | .bulkCopy spec => s.evalBulkCopy geometry thread environment oracle spec
  | .copyMBarrier spec => s.evalCopyMBarrier geometry thread environment spec
  | .tensorMapReplace spec => s.evalTensorMapReplace geometry thread environment oracle spec
  | .tma2D spec => s.evalTma2D geometry thread environment oracle spec
  | .wgmma spec => s.evalWgmma geometry thread environment oracle spec
  | .mma16816 spec => s.evalMma16816 geometry thread oracle spec
  | .ldMatrix spec => s.evalLdMatrix geometry thread environment oracle spec
  | .wgmmaFence =>
      .ok ((s.emitKinds geometry thread [.wgmmaControl ⟨s.pc, .fence⟩]).advance)
  | .asyncCommit .wgmma =>
      .ok ((s.emitKinds geometry thread
        [.wgmmaControl ⟨s.pc, .commit⟩, .asyncCommit .wgmma]).advance)
  | .asyncCommit family =>
      .ok ((s.emitKinds geometry thread [.asyncCommit family]).advance)
  | .asyncWait wait =>
      if wait.completion == .read && wait.family != .bulkCopy then
        .error (.memory "read-only completion is only defined for bulk copy groups")
      else
        let kinds := if wait.family == .wgmma then
          [.wgmmaControl ⟨s.pc, .wait wait.pending⟩, .asyncWait wait]
          else [.asyncWait wait]
        .ok ((s.emitKinds geometry thread kinds).advance)
  | .copyWaitAll =>
      .ok ((s.emitKinds geometry thread
        [.asyncCommit .copy, .asyncWait ⟨.copy, 0, .full⟩]).advance)
  | .fence semantics scope =>
      .ok ((s.emitKinds geometry thread [.fence semantics scope]).advance)
  | .proxyFence spec => s.evalProxyFence geometry thread environment spec
  | .aliasFence =>
      .ok ((s.emitKinds geometry thread [.aliasFence]).advance)
  | .barrier spec => s.evalBarrier geometry thread spec

/-- A barrier return here is a candidate event, not a scheduling assertion:
global matching/readiness must justify it. A finite prefix may include an
unjustified return, but such a candidate cannot satisfy the construct rules. -/
noncomputable def step (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (instruction : Instruction) : MachineState :=
  match s.status with
  | .running =>
      let guard := match instruction.guard with
        | none => Except.ok true
        | some p => s.predicate p
      match guard with
      | .error reason => { s with status := .fault reason }
      | .ok false => s.advance
      | .ok true =>
          match s.evalOpcode geometry thread profile environment oracle instruction.opcode with
          | .ok state => state
          | .error reason => { s with status := .fault reason }
  | _ => s

noncomputable def tick (program : List Instruction)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) (s : MachineState) : MachineState :=
  match s.status with
  | .running =>
      match program[s.pc]? with
      | none => { s with status := .fault (.invalidPC s.pc) }
      | some instruction =>
          s.step geometry thread profile environment oracle instruction
  | _ => s

/-- Arbitrary finite prefixes; no global instruction bound is imposed. -/
noncomputable def run (program : List Instruction)
    (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (environment : MemoryEnvironment)
    (oracle : Oracle) : Nat → MachineState
  | 0 => initial geometry thread
  | n+1 => tick program geometry thread profile environment oracle
      (run program geometry thread profile environment oracle n)

theorem step_false_guard (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (predicate : PredicateOperand) (opcode : Opcode)
    (hrunning : s.status = .running) (hguard : s.predicate predicate = .ok false) :
    s.step geometry thread profile environment oracle ⟨some predicate, opcode⟩ = s.advance := by
  simp [step, hrunning, hguard]

theorem tick_exited (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (s : MachineState)
    (h : s.status = .exited) :
    tick program geometry thread profile environment oracle s = s := by
  simp [tick, h]

theorem run_after_exit (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (n k : Nat)
    (h : (run program geometry thread profile environment oracle n).status = .exited) :
    run program geometry thread profile environment oracle (n+k) =
      run program geometry thread profile environment oracle n := by
  induction k with
  | zero => rfl
  | succ k ih =>
      change tick program geometry thread profile environment oracle
        (run program geometry thread profile environment oracle (n+k)) =
        run program geometry thread profile environment oracle n
      rw [ih]
      exact tick_exited program geometry thread profile environment oracle _ h

theorem step_scalar (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle)
    (instruction : ScalarInstruction) :
    s.step geometry thread profile environment oracle
      ⟨instruction.guard, .scalar instruction.opcode⟩ =
      s.stepScalar geometry thread profile oracle instruction := by
  cases instruction
  simp only [step, stepScalar, evalOpcode]
  rfl

end MachineState
end PTX.Model

namespace PTX.Model.MachineState

theorem tick_fault (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (s : MachineState) (fault : MachineFault)
    (h : s.status=.fault fault) :
    tick program geometry thread profile environment oracle s=s := by
  simp [tick,h]

theorem run_after_fault (program : List Instruction) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (profile : MachineProfile)
    (environment : MemoryEnvironment) (oracle : Oracle) (n k : Nat) (fault : MachineFault)
    (h : (run program geometry thread profile environment oracle n).status=.fault fault) :
    run program geometry thread profile environment oracle (n+k) =
      run program geometry thread profile environment oracle n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change tick program geometry thread profile environment oracle
      (run program geometry thread profile environment oracle (n+k)) = _
    rw [ih]
    exact tick_fault program geometry thread profile environment oracle _ fault h

end PTX.Model.MachineState
