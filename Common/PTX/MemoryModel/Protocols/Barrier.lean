import Common.PTX.Execution.Launch
import Common.PTX.MemoryModel.Relations.Ordering

namespace PTX.Model
universe u
namespace Event
variable {Byte : Type u}
def barrierArrival? (e : Event Byte) : Option (ProgramPoint × BarrierUse) :=
  match e.origin, e.kind with
  | .program p, .barrierArrive u => some (p, u)
  | _, _ => none

def barrierReturn? (e : Event Byte) : Option (ProgramPoint × BarrierUse) :=
  match e.origin, e.kind with
  | .program p, .barrierReturn u => some (p, u)
  | _, _ => none
end Event

namespace ExecutionGraph
variable {Byte : Type u}

def barrierArrival? (g : ExecutionGraph Byte) (id : Nat) :
    Option (ProgramPoint × BarrierUse) :=
  (g.event? id).bind Event.barrierArrival?

def barrierReturn? (g : ExecutionGraph Byte) (id : Nat) :
    Option (ProgramPoint × BarrierUse) :=
  (g.event? id).bind Event.barrierReturn?

def arrivalOf (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (thread : ThreadId) (resource generation : Nat) (a : Nat) : Prop :=
  ∃ p use, g.barrierArrival? a = some (p, use) ∧ p.thread = thread ∧
    use.resource = resource ∧ matching.generation a = generation

/-- The paper's full-CTA exemption: this thread exited, and every arrival of
this thread on the resource belongs to an earlier generation. -/
def exitedBeforeGeneration (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (thread : ThreadId) (resource generation : Nat) : Prop :=
  (∃ id e p, g.event? id = some e ∧ e.origin = .program p ∧
    p.thread = thread ∧ e.kind = .threadExit) ∧
  ∀ a p use, g.barrierArrival? a = some (p, use) →
    p.thread = thread → use.resource = resource →
    matching.generation a < generation

def PairedBarrierReturns (g : ExecutionGraph Byte)
    (matching : BarrierMatching) : Prop :=
  ∀ ret point use,g.barrierReturn? ret=some (point,use) →
    point.slot=1 ∧ point.phase=1 ∧
      ∃ arrival,g.barrierArrival? arrival=some (⟨point.thread,point.instruction,0,0⟩,use) ∧
        matching.generation arrival=matching.generation ret

/-- Rules for the full-CTA case described in §3.5. Named-count and reduction
barriers need additional readiness rules. This component by itself is not
an acceptance predicate for either named-count or reduction barriers. -/
structure FullCTABarrierRules (g : ExecutionGraph Byte)
    (geometry : LaunchGeometry) (matching : BarrierMatching) : Prop where
  resourceBounds : ∀ a p use, g.barrierArrival? a = some (p, use) → use.resource < 16
  ownArrival : ∀ ret p use, g.barrierReturn? ret = some (p, use) →
    ∃ a, g.arrivalOf matching p.thread use.resource (matching.generation ret) a ∧
      g.po a ret
  uniqueArrival : ∀ a b p q useA useB,
    g.barrierArrival? a = some (p, useA) →
    g.barrierArrival? b = some (q, useB) →
    p.thread = q.thread → useA.resource = useB.resource →
    matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b p q useA useB,
    g.barrierArrival? a = some (p, useA) →
    g.barrierArrival? b = some (q, useB) →
    p.thread = q.thread → useA.resource = useB.resource → g.po a b →
    matching.generation a < matching.generation b
  ready : ∀ ret p use, g.barrierReturn? ret = some (p, use) → use.count = none →
    ∀ thread, thread ∈ geometry.threads → thread.cta = p.thread.cta →
      (∃ a, g.arrivalOf matching thread use.resource (matching.generation ret) a) ∨
      g.exitedBeforeGeneration matching thread use.resource (matching.generation ret)

  /-- A return uses its same-invocation emitted arrival generation. -/
  pairedReturn : g.PairedBarrierReturns matching

theorem arrival_info (g : ExecutionGraph Byte) (id : Nat) (p : ProgramPoint)
    (use : BarrierUse) (h : g.barrierArrival? id = some (p, use)) :
    ∃ e, g.event? id = some e ∧ e.origin = .program p ∧
      e.kind = .barrierArrive use := by
  unfold barrierArrival? at h
  cases he : g.event? id with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.bind_some] at h
    cases ho : e.origin <;> cases hk : e.kind <;>
      simp_all [Event.barrierArrival?]

theorem return_info (g : ExecutionGraph Byte) (id : Nat) (p : ProgramPoint)
    (use : BarrierUse) (h : g.barrierReturn? id = some (p, use)) :
    ∃ e, g.event? id = some e ∧ e.origin = .program p ∧
      e.kind = .barrierReturn use := by
  unfold barrierReturn? at h
  cases he : g.event? id with
  | none => simp [he] at h
  | some e =>
    simp only [he, Option.bind_some] at h
    cases ho : e.origin <;> cases hk : e.kind <;>
      simp_all [Event.barrierReturn?]

theorem nonexempt_thread_synchronizes
    (g : ExecutionGraph Byte) (geometry : LaunchGeometry) (matching : BarrierMatching)
    (rules : g.FullCTABarrierRules geometry matching)
    (ret : Nat) (p : ProgramPoint) (use : BarrierUse)
    (hret : g.barrierReturn? ret = some (p, use)) (hfull : use.count = none)
    (thread : ThreadId) (hlaunched : thread ∈ geometry.threads)
    (hcta : thread.cta = p.thread.cta)
    (hactive : ¬ g.exitedBeforeGeneration matching thread use.resource
      (matching.generation ret)) :
    ∃ arr, g.arrivalOf matching thread use.resource (matching.generation ret) arr ∧
      g.barrierSW matching arr ret := by
  rcases rules.ready ret p use hret hfull thread hlaunched hcta with harr | hexit
  · obtain ⟨arr, harrival⟩ := harr
    obtain ⟨ap, au, hinfo, hthread, hresource, hgeneration⟩ := harrival
    obtain ⟨ae, hae, haorigin, hakind⟩ := g.arrival_info arr ap au hinfo
    obtain ⟨re, hre, hrorigin, hrkind⟩ := g.return_info ret p use hret
    exact ⟨arr, ⟨ap, au, hinfo, hthread, hresource, hgeneration⟩,
      ae, re, ap, p, au, use, hae, hre, haorigin, hrorigin, hakind, hrkind,
      by simpa [hthread] using hcta, hresource, hgeneration⟩
  · exact False.elim (hactive hexit)

#print axioms nonexempt_thread_synchronizes
end ExecutionGraph
end PTX.Model
