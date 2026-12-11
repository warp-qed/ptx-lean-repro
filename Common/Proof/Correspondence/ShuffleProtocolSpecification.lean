import Common.Proof.Correspondence.ShuffleSpecification

namespace PTX.Model.PaperShuffle

def SyncEvent (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (record : ShuffleRecord) : Prop :=
  graph.event? id = some ⟨.program point, .shuffle record⟩

def SameWarp (first last : ThreadId) : Prop :=
  first.cta = last.cta ∧ first.warp = last.warp

def Includes (control : ShuffleControl) (lane : Fin 32) : Prop :=
  control.members.getLsbD lane.val = true

/-- The independently checked PTX pseudocode chooses the executing lane
when its predicate is false. Offset/clamp remain local to this source query. -/
def SourceLane (mode : ShuffleMode) (lane : Fin 32) (control : ShuffleControl) : Int :=
  if ShuffleSpecification.predicate mode lane control = true then
    ShuffleSpecification.candidate mode lane control else (lane.val : Int)

def Exempt (graph : ExecutionGraph SymbolicByte) (matching : ShuffleMatching)
    (thread : ThreadId) (generation : Nat) : Prop :=
  (∃ id point, graph.event? id = some ⟨.program point, .threadExit⟩ ∧ point.thread = thread) ∧
  ∀ id point record, SyncEvent graph id point record → point.thread = thread →
    matching.generation id < generation

/-- Actual-event presentation of the retained paper shuffle matching model.
Only mode/member mask agree across a generation. Offset,clamp and input
values may vary by lane;inactive/nonmember sources get no value guarantee.
This specification does not assert architecture-specific convergence. -/
structure FullRules (graph : ExecutionGraph SymbolicByte) (geometry : LaunchGeometry)
    (matching : ShuffleMatching) : Prop where
  ownMembership : ∀ id point record, SyncEvent graph id point record →
    Includes record.control point.thread.lane
  uniqueLane : ∀ a b first last ra rb,
    SyncEvent graph a first ra → SyncEvent graph b last rb →
    first.thread = last.thread → matching.generation a = matching.generation b → a = b
  generationOrder : ∀ a b first last ra rb,
    SyncEvent graph a first ra → SyncEvent graph b last rb →
    graph.po a b → matching.generation a < matching.generation b
  qualifiers : ∀ a b first last ra rb,
    SyncEvent graph a first ra → SyncEvent graph b last rb →
    SameWarp first.thread last.thread → matching.generation a = matching.generation b →
    ra.mode = rb.mode ∧ ra.control.members = rb.control.members
  ready : ∀ id point record, SyncEvent graph id point record →
    ∀ thread, thread ∈ geometry.threads → SameWarp thread point.thread →
    Includes record.control thread.lane →
      (∃ other otherPoint otherRecord, SyncEvent graph other otherPoint otherRecord ∧
        otherPoint.thread = thread ∧ matching.generation other = matching.generation id) ∨
      Exempt graph matching thread (matching.generation id)
  value : ∀ a b first last ra rb,
    SyncEvent graph a first ra → SyncEvent graph b last rb →
    SameWarp first.thread last.thread → matching.generation a = matching.generation b →
    (last.thread.lane.val : Int) = SourceLane ra.mode first.thread.lane ra.control →
    Includes ra.control last.thread.lane → ra.output = rb.input

end PTX.Model.PaperShuffle
