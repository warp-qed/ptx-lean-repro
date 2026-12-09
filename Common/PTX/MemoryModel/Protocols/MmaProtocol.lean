import Common.PTX.MemoryModel.Relations.Ordering
import Common.PTX.Execution.Launch

namespace PTX.Model

structure Mma16816Matching where
  generation : Nat → Nat

structure Mma16816Group where
  id : Fin 32 → Nat
  point : Fin 32 → ProgramPoint
  record : Fin 32 → Mma16816Record

namespace ExecutionGraph
universe u
variable {Byte : Type u}

def mma16816? (g : ExecutionGraph Byte) (id : Nat) :
    Option (ProgramPoint × Mma16816Record) :=
  match g.event? id with
  | some event => match event.origin, event.kind with
    | .program point, .mma16816 record => some (point, record)
    | _, _ => none
  | none => none

/-- Every fragment supplier is an actual event of the matched warp, with the
same static instruction and format. Dynamic instruction counters need not
coincide: lanes may have taken different paths before reconverging. -/
def validMma16816Group (g : ExecutionGraph Byte) (matching : Mma16816Matching)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record)
    (group : Mma16816Group) : Prop :=
  ∀ lane, g.mma16816? (group.id lane) = some (group.point lane, group.record lane) ∧
    (group.point lane).thread.cta = point.thread.cta ∧
    (group.point lane).thread.warp = point.thread.warp ∧
    (group.point lane).thread.lane = lane ∧
    matching.generation (group.id lane) = matching.generation id ∧
    (group.record lane).format = record.format ∧
    (group.record lane).pc = record.pc

/-- Synchronous m16n8k16 semantics. The value rule computes a matrix product
from actual register-fragment inputs; it is independent of all kernel layouts,
launch sizes and postconditions. No memory sw edge is added by mma.sync. -/
structure Mma16816Protocol (g : ExecutionGraph Byte) (geometry : LaunchGeometry)
    (matching : Mma16816Matching) : Prop where
  form : ∀ id point record, g.mma16816? id = some (point, record) →
    record.format.isHalf = true
  complete : ∀ id point record, g.mma16816? id = some (point, record) →
    ∃ group, g.validMma16816Group matching id point record group ∧
      ∀ lane, (group.point lane).thread ∈ geometry.threads
  unique : ∀ a b p q ra rb,
    g.mma16816? a = some (p, ra) → g.mma16816? b = some (q, rb) →
    p.thread = q.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q ra rb,
    g.mma16816? a = some (p, ra) → g.mma16816? b = some (q, rb) →
    g.po a b → matching.generation a < matching.generation b
  result : ∀ id point record group, g.mma16816? id = some (point, record) →
    g.validMma16816Group matching id point record group →
    ∀ element, record.result element =
      mma16816Expected group.record point.thread.lane element

theorem mma16816_result_from_actual_group (g : ExecutionGraph Byte)
    (geometry : LaunchGeometry) (matching : Mma16816Matching)
    (rules : g.Mma16816Protocol geometry matching)
    (id : Nat) (point : ProgramPoint) (record : Mma16816Record)
    (h : g.mma16816? id = some (point, record)) :
    ∃ group, g.validMma16816Group matching id point record group ∧
      (∀ lane, (group.point lane).thread ∈ geometry.threads) ∧
      ∀ element, record.result element =
        mma16816Expected group.record point.thread.lane element := by
  obtain ⟨group, hvalid, hlaunched⟩ := rules.complete id point record h
  exact ⟨group, hvalid, hlaunched, rules.result id point record group h hvalid⟩

end ExecutionGraph
end PTX.Model
