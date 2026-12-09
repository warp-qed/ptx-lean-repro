import Common.PTX.MemoryModel.Relations.Ordering
import Common.PTX.Execution.Launch

namespace PTX.Model
universe u

structure WgmmaControlMatching where
  generation : Nat → Nat

structure WgmmaControlGroup where
  id : Fin 128 → Nat
  point : Fin 128 → ProgramPoint
  record : Fin 128 → WgmmaControlRecord

namespace ExecutionGraph
variable {Byte : Type u}

def wgmmaControl? (g : ExecutionGraph Byte) (id : Nat) :
    Option (ProgramPoint × WgmmaControlRecord) :=
  match g.event? id with
  | some event => match event.origin, event.kind with
    | .program point, .wgmmaControl record => some (point, record)
    | _, _ => none
  | none => none

def validWgmmaControlGroup (g : ExecutionGraph Byte) (matching : WgmmaControlMatching)
    (id : Nat) (point : ProgramPoint) (record : WgmmaControlRecord)
    (group : WgmmaControlGroup) : Prop :=
  ∀ lane, g.wgmmaControl? (group.id lane) = some (group.point lane, group.record lane) ∧
    sameWarpgroup (group.point lane).thread point.thread ∧
    wgmmaThreadLane (group.point lane).thread = lane ∧
    matching.generation (group.id lane) = matching.generation id ∧
    (group.record lane).pc = record.pc ∧ (group.record lane).kind = record.kind

/-- sync.aligned control participation. This adds NO memory SW: wgmma.fence
orders register accesses; an async proxy fence is a different instruction.
Register-access safety and data/result completion are additional requirements. -/
structure WgmmaControlProtocol (g : ExecutionGraph Byte) (geometry : LaunchGeometry)
    (matching : WgmmaControlMatching) : Prop where
  complete : ∀ id point record, g.wgmmaControl? id = some (point, record) →
    ∃ group, g.validWgmmaControlGroup matching id point record group ∧
      ∀ lane, (group.point lane).thread ∈ geometry.threads
  unique : ∀ a b p q ra rb,
    g.wgmmaControl? a = some (p, ra) → g.wgmmaControl? b = some (q, rb) →
    p.thread = q.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q ra rb,
    g.wgmmaControl? a = some (p, ra) → g.wgmmaControl? b = some (q, rb) →
    g.po a b → matching.generation a < matching.generation b

theorem wgmma_control_has_all_actual_lanes (g : ExecutionGraph Byte)
    (geometry : LaunchGeometry) (matching : WgmmaControlMatching)
    (rules : g.WgmmaControlProtocol geometry matching)
    (id : Nat) (point : ProgramPoint) (record : WgmmaControlRecord)
    (h : g.wgmmaControl? id = some (point, record)) (lane : Fin 128) :
    ∃ other p r, g.wgmmaControl? other = some (p, r) ∧
      sameWarpgroup p.thread point.thread ∧ wgmmaThreadLane p.thread = lane ∧
      r.pc = record.pc ∧ r.kind = record.kind ∧ p.thread ∈ geometry.threads := by
  obtain ⟨group, hvalid, hlaunched⟩ := rules.complete id point record h
  have hmember := hvalid lane
  exact ⟨group.id lane, group.point lane, group.record lane, hmember.1,
    hmember.2.1, hmember.2.2.1, hmember.2.2.2.2.1, hmember.2.2.2.2.2,
    hlaunched lane⟩

end ExecutionGraph
end PTX.Model
