import Common.PTX.MemoryModel.Protocols.Barrier

namespace PTX.Model.PaperCTA
universe u
variable {Byte : Type u}

/-- Paper3.5's actual arrival and return events, stated directly from the
public event list rather than through the model's barrier query helpers. -/
def Arrival (g : ExecutionGraph Byte) (id : Nat) (point : ProgramPoint) (use : BarrierUse) : Prop :=
  g.event? id = some ⟨.program point, .barrierArrive use⟩

def Return (g : ExecutionGraph Byte) (id : Nat) (point : ProgramPoint) (use : BarrierUse) : Prop :=
  g.event? id = some ⟨.program point, .barrierReturn use⟩

def Arrived (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (thread : ThreadId) (resource generation id : Nat) : Prop :=
  ∃ point use, Arrival g id point use ∧ point.thread = thread ∧
    use.resource = resource ∧ matching.generation id = generation

/-- Exit is an actual event. Every arrival on this resource, including ones
elsewhere in the finite candidate, must belong to a strictly earlier use. -/
def Exempt (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (thread : ThreadId) (resource generation : Nat) : Prop :=
  (∃ id point, g.event? id = some ⟨.program point, .threadExit⟩ ∧ point.thread = thread) ∧
  ∀ id point use, Arrival g id point use → point.thread = thread → use.resource = resource →
    matching.generation id < generation

/-- Every actual same-generation arrival synchronizes with every return in
that CTA/resource. Exit exemptions do not manufacture an arrival or SW edge. -/
def Synchronizes (g : ExecutionGraph Byte) (matching : BarrierMatching) (arrival ret : Nat) : Prop :=
  ∃ first last useA useR, Arrival g arrival first useA ∧ Return g ret last useR ∧
    first.thread.cta = last.thread.cta ∧ useA.resource = useR.resource ∧
    matching.generation arrival = matching.generation ret

/-- Scope of the reverse comparison: full-CTA returns with omitted counts.
Named-count rules remain a retained extra protocol, not a claim of paper3.5. -/
def UncountedReturns (g : ExecutionGraph Byte) : Prop :=
  ∀ ret point use, Return g ret point use → use.count = none

/-- Full-CTA matching, generation reuse and readiness over actual events.
Resource bounds and exact emitted-call metadata are representation/legality
conditions retained with the paper's readiness and synchronization rules.
This definition does not assert ISA aligned convergence or UB-freedom. -/
structure FullRules (g : ExecutionGraph Byte) (geometry : LaunchGeometry)
    (matching : BarrierMatching) : Prop where
  resourceBounds : ∀ id point use, Arrival g id point use → use.resource < 16
  ownArrival : ∀ ret point use, Return g ret point use →
    ∃ id, Arrived g matching point.thread use.resource (matching.generation ret) id ∧ g.po id ret
  uniqueArrival : ∀ a b first last useA useB,
    Arrival g a first useA → Arrival g b last useB → first.thread = last.thread →
    useA.resource = useB.resource → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b first last useA useB,
    Arrival g a first useA → Arrival g b last useB → first.thread = last.thread →
    useA.resource = useB.resource → g.po a b → matching.generation a < matching.generation b
  ready : ∀ ret point use, Return g ret point use → use.count = none →
    ∀ thread, thread ∈ geometry.threads → thread.cta = point.thread.cta →
      (∃ id, Arrived g matching thread use.resource (matching.generation ret) id) ∨
      Exempt g matching thread use.resource (matching.generation ret)
  sameInvocation : ∀ ret point use, Return g ret point use →
    point.slot = 1 ∧ point.phase = 1 ∧
      ∃ id, Arrival g id ⟨point.thread, point.instruction, 0, 0⟩ use ∧
        matching.generation id = matching.generation ret

end PTX.Model.PaperCTA
