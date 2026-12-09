import Common.PTX.MemoryModel.Protocols.WgmmaControl
import Common.PTX.Base.Layouts.WgmmaMatrices
import Common.PTX.MemoryModel.Protocols.AsyncGroups
import Common.PTX.Base.Layouts.WgmmaLayout

namespace PTX.Model
universe u

structure WgmmaMatching where
  generation : Nat → Nat

structure WgmmaGroup (n : WgmmaN) where
  id : Fin 128 → Nat
  point : Fin 128 → ProgramPoint
  record : Fin 128 → WgmmaIssueRecord n

namespace ExecutionGraph
variable {Byte : Type u}

def wgmmaIssue? (g : ExecutionGraph Byte) (id : Nat) :
    Option (ProgramPoint × (Σ n : WgmmaN, WgmmaIssueRecord n)) :=
  match g.event? id with
  | some event => match event.origin, event.kind with
    | .program point, .wgmmaIssue n record => some (point, ⟨n, record⟩)
    | _, _ => none
  | none => none

def wgmmaAsyncIssueOf (g : ExecutionGraph Byte) (operation issue : Nat) : Prop :=
  ∃ point n record issuePoint issueRecord,
    g.wgmmaIssue? operation = some (point, ⟨n, record⟩) ∧
    g.asyncIssue? issue = some (issuePoint, issueRecord) ∧
    point.thread = issuePoint.thread ∧ point.instruction = issuePoint.instruction ∧
    issueRecord.identity = ⟨point.thread, point.instruction, 0⟩ ∧
    issueRecord.completion = .group .wgmma

def validWgmmaGroup (g : ExecutionGraph Byte) (matching : WgmmaMatching)
    {n : WgmmaN} (id : Nat) (point : ProgramPoint) (record : WgmmaIssueRecord n)
    (group : WgmmaGroup n) : Prop :=
  ∀ lane,
    g.wgmmaIssue? (group.id lane) = some (group.point lane, ⟨n, group.record lane⟩) ∧
    sameWarpgroup (group.point lane).thread point.thread ∧
    wgmmaThreadLane (group.point lane).thread = lane ∧
    matching.generation (group.id lane) = matching.generation id ∧
    (group.record lane).pc = record.pc ∧
    (group.record lane).format = record.format ∧
    (group.record lane).aStorage.sameLayout record.aStorage ∧
    (group.record lane).bDescriptor = record.bDescriptor ∧
    (group.record lane).transposeB = record.transposeB ∧
    (group.record lane).negateA = record.negateA ∧
    (group.record lane).negateB = record.negateB

end ExecutionGraph
namespace ExecutionGraph

/-- These are actual per-element weak async reads, including their byte
payloads. No mathematical input matrix or expected output appears here. -/
def wgmmaInputRead (g : ExecutionGraph SymbolicByte) (point : ProgramPoint)
    (slot : Nat) (address : BitVec 64) (format : FloatFormat) (value : ℝ)
    (id : Nat) : Prop :=
  ∃ event operation access,
    g.event? id = some event ∧
    event.origin = .asynchronous point.thread point.instruction 0 slot ∧
    g.memory? id = some operation ∧ operation.issuer = .gpuThread point.thread ∧
    operation.kind = .load ∧ operation.attributes = ⟨.weak, none, .async⟩ ∧
    operation.read = some access ∧ operation.write = none ∧
    access.footprint.space = .shared point.thread.cta ∧
    access.footprint.base = address ∧
    ∃ size : access.footprint.size = format.bytes,
      ∀ i : Fin format.bytes, access.payload (i.cast size.symm) = realBytes format value i

/-- Participation, descriptor equality and source-read binding only. This is
not the completed WGMMA result protocol: fence/register lifetime/completion
safety must guard the numerical rule. scale-d is deliberately not required
to be uniform: it controls each participant's own accumulator contribution. -/
structure WgmmaGroupRules (g : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : WgmmaMatching) : Prop where
  form : ∀ id point n record, g.wgmmaIssue? id = some (point, ⟨n, record⟩) →
    record.format.isHalf = true
  complete : ∀ id point n record, g.wgmmaIssue? id = some (point, ⟨n, record⟩) →
    ∃ group, g.validWgmmaGroup matching id point record group ∧
      ∀ lane, (group.point lane).thread ∈ geometry.threads
  unique : ∀ a b p q n m (ra : WgmmaIssueRecord n) (rb : WgmmaIssueRecord m),
    g.wgmmaIssue? a = some (p, ⟨n, ra⟩) → g.wgmmaIssue? b = some (q, ⟨m, rb⟩) →
    p.thread = q.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q n m (ra : WgmmaIssueRecord n) (rb : WgmmaIssueRecord m),
    g.wgmmaIssue? a = some (p, ⟨n, ra⟩) → g.wgmmaIssue? b = some (q, ⟨m, rb⟩) →
    g.po a b → matching.generation a < matching.generation b
  issued : ∀ id point n record, g.wgmmaIssue? id = some (point, ⟨n, record⟩) →
    ∃ issue, g.wgmmaAsyncIssueOf id issue
  sharedA : ∀ id point n record descriptor transpose,
    g.wgmmaIssue? id = some (point, ⟨n, record⟩) →
    record.aStorage = .shared descriptor transpose →
    ∀ element, ∃ read,
      g.wgmmaInputRead point element.val
        (wgmmaOperandByteAddress descriptor .b16 (wgmmaMajorFromTranspose transpose)
          (wgmma64A (wgmmaThreadLane point.thread) element).row.val
          (wgmma64A (wgmmaThreadLane point.thread) element).column.val)
        record.format (record.a element) read
  sharedB : ∀ id point n record, g.wgmmaIssue? id = some (point, ⟨n, record⟩) →
    ∀ piece, ∃ read,
      g.wgmmaInputRead point (8 + piece.val)
        (wgmmaOperandByteAddress record.bDescriptor .b16
          (wgmmaMajorFromTranspose record.transposeB)
          (wgmma64B n (wgmmaThreadLane point.thread) piece).column.val
          (wgmma64B n (wgmmaThreadLane point.thread) piece).row.val)
        record.format (record.b piece) read

theorem wgmma_input_read_is_outside_po (g : ExecutionGraph SymbolicByte)
    (point : ProgramPoint) (slot : Nat) (address : BitVec 64)
    (format : FloatFormat) (value : ℝ) (id : Nat)
    (h : g.wgmmaInputRead point slot address format value id) :
    (∀ other, ¬ g.po id other) ∧ (∀ other, ¬ g.po other id) := by
  obtain ⟨event, _, _, he, ho, _⟩ := h
  exact g.async_not_in_po id event point.thread point.instruction 0 slot he ho

end ExecutionGraph
end PTX.Model
