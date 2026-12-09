import Common.PTX.Execution.Machine
import Common.PTX.MemoryModel.Relations.Ordering

namespace PTX.Model

structure ShuffleInstruction where
  mode : ShuffleMode
  dst : Register
  predicateDst : Option Register
  input : Operand
  offset : Operand
  clamp : Operand
  members : Operand

namespace MachineState

noncomputable def evalShuffle (s : MachineState) (geometry : LaunchGeometry)
    (thread : ThreadCoord geometry) (oracle : Oracle) (spec : ShuffleInstruction) :
    Except MachineFault MachineState := do
  let input ← s.operand geometry thread spec.input
  if !decide (shuffleWord input) then throw .operandType
  let offset ← bits 32 (← s.operand geometry thread spec.offset)
  let clamp ← bits 32 (← s.operand geometry thread spec.clamp)
  let members ← bits 32 (← s.operand geometry thread spec.members)
  let output ← readOracle oracle s.query
  if !decide (shuffleWord output) then throw .oracleType
  let control : ShuffleControl := ⟨offset, clamp, members⟩
  let (_, valid) := shufflePartner spec.mode (geometry.threadId thread).lane control
  let record : ShuffleRecord := ⟨spec.mode, control, input, output⟩
  let next := s.advance
  let next : MachineState := { next with
    query := s.query + 1
    events := s.events ++ [
      { origin := .program ⟨geometry.threadId thread, s.instruction, 0, 0⟩
        kind := .shuffle record }] }
  let next := next.write spec.dst output
  return match spec.predicateDst with
    | none => next
    | some dst => next.write dst (.predicate valid)
end MachineState

def Event.shuffle? (e : Event SymbolicByte) : Option (ProgramPoint × ShuffleRecord) :=
  match e.origin, e.kind with
  | .program point, .shuffle record => some (point, record)
  | _, _ => none

structure ShuffleMatching where
  generation : Nat → Nat

namespace ExecutionGraph

def shuffle? (g : ExecutionGraph SymbolicByte) (id : Nat) :
    Option (ProgramPoint × ShuffleRecord) :=
  (g.event? id).bind Event.shuffle?

def sameWarpThreads (a b : ThreadId) : Prop :=
  a.cta = b.cta ∧ a.warp = b.warp

def shuffleExitedBefore (g : ExecutionGraph SymbolicByte) (matching : ShuffleMatching)
    (thread : ThreadId) (generation : Nat) : Prop :=
  (∃ id event point, g.event? id = some event ∧
    event.origin = .program point ∧ point.thread = thread ∧ event.kind = .threadExit) ∧
  ∀ id point record, g.shuffle? id = some (point, record) →
    point.thread = thread → matching.generation id < generation

/-- Matching constrains register communication only. shfl.sync is not a memory
barrier and adds no synchronizes-with or proxy-preservation edges. Undefined
inactive/nonmember source cases get no value-equality guarantee. Architecture
specific convergence/UB obligations remain in target validation. -/
structure ShuffleRules (g : ExecutionGraph SymbolicByte)
    (geometry : LaunchGeometry) (matching : ShuffleMatching) : Prop where
  ownMembership : ∀ id point record, g.shuffle? id = some (point, record) →
    record.control.includes point.thread.lane
  uniqueLane : ∀ a b p q ra rb,
    g.shuffle? a = some (p, ra) → g.shuffle? b = some (q, rb) →
    p.thread = q.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q ra rb,
    g.shuffle? a = some (p, ra) → g.shuffle? b = some (q, rb) →
    g.po a b → matching.generation a < matching.generation b
  qualifiers : ∀ a b p q ra rb,
    g.shuffle? a = some (p, ra) → g.shuffle? b = some (q, rb) →
    sameWarpThreads p.thread q.thread → matching.generation a = matching.generation b →
    ra.mode = rb.mode ∧ ra.control.members = rb.control.members
  ready : ∀ id point record, g.shuffle? id = some (point, record) →
    ∀ thread, thread ∈ geometry.threads → sameWarpThreads thread point.thread →
    record.control.includes thread.lane →
      (∃ other otherPoint otherRecord,
        g.shuffle? other = some (otherPoint, otherRecord) ∧
        otherPoint.thread = thread ∧ matching.generation other = matching.generation id) ∨
      g.shuffleExitedBefore matching thread (matching.generation id)
  value : ∀ a b p q ra rb,
    g.shuffle? a = some (p, ra) → g.shuffle? b = some (q, rb) →
    sameWarpThreads p.thread q.thread → matching.generation a = matching.generation b →
    q.thread.lane = (shufflePartner ra.mode p.thread.lane ra.control).1 →
    ra.control.includes q.thread.lane → ra.output = rb.input

theorem shuffle_self_value (g : ExecutionGraph SymbolicByte)
    (geometry : LaunchGeometry) (matching : ShuffleMatching)
    (rules : g.ShuffleRules geometry matching) (id : Nat)
    (point : ProgramPoint) (record : ShuffleRecord)
    (h : g.shuffle? id = some (point, record))
    (hself : (shufflePartner record.mode point.thread.lane record.control).1 =
      point.thread.lane) : record.output = record.input := by
  exact rules.value id id point point record record h h ⟨rfl, rfl⟩ rfl
    hself.symm (rules.ownMembership id point record h)

end ExecutionGraph
end PTX.Model
