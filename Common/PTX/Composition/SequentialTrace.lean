import Common.PTX.Composition.Sequential

namespace PTX.Model
set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

/-- A concrete launch and its actual interpreted candidate, boundaries and
observations. There is no replacement interpreter or chosen expected output. -/
structure SequentialSnapshot where
  kernel : KernelLaunch
  observed : ObservedExecution kernel

noncomputable def SequentialSnapshot.events (snapshot : SequentialSnapshot) :
    List (Event SymbolicByte) := snapshot.observed.events

def SequentialSnapshot.launch (snapshot : SequentialSnapshot) : LaunchId :=
  snapshot.kernel.geometry.launch

/-- A historical event keeps its actual launch, finite local event index and
address map. The stage number records stream position, not program order. -/
structure SequentialLocatedEvent where
  stage : Nat
  snapshot : SequentialSnapshot
  localId : Fin snapshot.events.length

noncomputable def SequentialLocatedEvent.event (located : SequentialLocatedEvent) :
    Event SymbolicByte := (located.snapshot.events)[located.localId.val]'located.localId.isLt

def SequentialLocatedEvent.layout (located : SequentialLocatedEvent) : Layout :=
  located.snapshot.kernel.memory.layout

def SequentialLocatedEvent.afterStage (located : SequentialLocatedEvent) :
    SequentialLocatedEvent := {located with stage:=located.stage+1}

noncomputable def SequentialSnapshot.locations (snapshot : SequentialSnapshot)
    (stage : Nat) : List SequentialLocatedEvent :=
  List.ofFn (fun localId : Fin snapshot.events.length=>⟨stage,snapshot,localId⟩)

/-- Raw finite history for a stream. The next launch consumes head.observe,
as in the current pipeline. There is deliberately no per-launch Consistent
field: a future shared rf/co witness must be able to cite actual older
descriptor writes instead of filtering out cached values in advance. This
data type by itself is not an accepted or consistent stream execution. -/
inductive SequentialTrace :
    List SequentialStage → InitialMemory → InitialMemory → Type
  | nil (initial : InitialMemory) : SequentialTrace [] initial initial
  | cons {stage : SequentialStage} {rest : List SequentialStage}
      {initial final : InitialMemory}
      (head : ObservedExecution (stage.launch initial))
      (tail : SequentialTrace rest head.observe final) :
      SequentialTrace (stage::rest) initial final

namespace SequentialTrace
variable {stages : List SequentialStage} {initial final : InitialMemory}

noncomputable def snapshots {stages : List SequentialStage} {initial final : InitialMemory} : SequentialTrace stages initial final → List SequentialSnapshot
  | .nil _=>[]
  | @cons stage _ incoming _ head tail=>⟨stage.launch incoming,head⟩::tail.snapshots

/-- The first actual launch's initialization image is retained separately
from successor snapshots. Boundary private initialization still needs an
explicit history interpretation before a common memory witness is assembled. -/
noncomputable def initialImage (trace : SequentialTrace stages initial final) : InitialMemory :=
  match trace.snapshots with
  | []=>initial
  | snapshot::_=>snapshot.kernel.initial

noncomputable def locations {stages : List SequentialStage} {initial final : InitialMemory} : SequentialTrace stages initial final → List SequentialLocatedEvent
  | .nil _=>[]
  | @cons stage _ incoming _ head tail=>
      (SequentialSnapshot.mk (stage.launch incoming) head).locations 0 ++ tail.locations.map (·.afterStage)

noncomputable def events (trace : SequentialTrace stages initial final) :
    List (Event SymbolicByte) := trace.locations.map (·.event)

noncomputable def locate (trace : SequentialTrace stages initial final)
    (id : Nat) : Option SequentialLocatedEvent := trace.locations[id]?

/-- Prefix length of actual event blocks,used solely for identities. -/
noncomputable def offset {stages : List SequentialStage} {initial final : InitialMemory} :
    SequentialTrace stages initial final → Nat → Nat
  | .nil _,_=>0
  | .cons _ _,0=>0
  | .cons head tail,stage+1=>head.events.length+tail.offset stage

noncomputable def eventIndex (trace : SequentialTrace stages initial final)
    (located : SequentialLocatedEvent) : Nat :=
  trace.offset located.stage+located.localId.val

def Complete {stages : List SequentialStage} {initial final : InitialMemory} : SequentialTrace stages initial final → Prop
  | .nil _=>True
  | .cons head tail=>head.execution.Complete ∧ tail.Complete

/-- Per-launch certificates can be carried across unchanged. This is an
explicit bridge property, not the future shared-history consistency rule. -/
def LocalCertificates {stages : List SequentialStage} {initial final : InitialMemory} : SequentialTrace stages initial final → Prop
  | .nil _=>True
  | .cons head tail=>Consistent head ∧ tail.LocalCertificates

noncomputable def reads (trace : SequentialTrace stages initial final) (id : Nat)
    (byte : PhysicalByte) (value : SymbolicByte) : Prop :=
  ∃ located operation, trace.locate id=some located ∧
    located.event.memory?=some operation ∧ operation.reads located.layout byte value

noncomputable def writes (trace : SequentialTrace stages initial final) (id : Nat)
    (byte : PhysicalByte) (value : SymbolicByte) : Prop :=
  ∃ located operation, trace.locate id=some located ∧
    located.event.memory?=some operation ∧ operation.writes located.layout byte value

/-- Program order remains exactly the recorded per-thread relation. -/
noncomputable def po (trace : SequentialTrace stages initial final) (first last : Nat) : Prop :=
  ∃ left right p q, trace.locate first=some left ∧ trace.locate last=some right ∧
    left.event.programPoint=some p ∧ right.event.programPoint=some q ∧ p.before q

/-- Explicit adjacent-task API synchronization in this stream. These control
edges are not themselves a blanket proxy refresh or a memory-order closure.
The final common proxy/cause assembly still has to consume them correctly. -/
noncomputable def apiSW (trace : SequentialTrace stages initial final) (first last : Nat) : Prop :=
  ∃ left right,trace.locate first=some left ∧ trace.locate last=some right ∧
    left.stage+1=right.stage ∧
    left.snapshot.observed.execution.Complete ∧
    left.snapshot.launch.device=right.snapshot.launch.device ∧
    left.event.origin=.boundary left.snapshot.launch ∧
    left.event.kind=.boundary .kernelEnd ∧
    right.event.origin=.boundary right.snapshot.launch ∧
    right.event.kind=.boundary .kernelStart

noncomputable def toCertifiedHistory {stages : List SequentialStage} {initial final : InitialMemory}
    (trace : SequentialTrace stages initial final)
    (certificates : trace.LocalCertificates) (complete : trace.Complete) :
    SequentialHistory stages initial final :=
  match trace with
  | .nil memory=>.nil memory
  | .cons head tail=>.cons head certificates.1 complete.1
      (tail.toCertifiedHistory certificates.2 complete.2)

end SequentialTrace

noncomputable def SequentialHistory.toTrace {stages : List SequentialStage}
    {initial final : InitialMemory} (history : SequentialHistory stages initial final) :
    SequentialTrace stages initial final :=
  match history with
  | .nil memory=>.nil memory
  | .cons head _ _ tail=>.cons head tail.toTrace

noncomputable def SequentialExecution.trace {stages : List SequentialStage}
    {initial final : InitialMemory} (execution : SequentialExecution stages initial final) :
    SequentialTrace stages initial final := execution.history.toTrace

end PTX.Model
