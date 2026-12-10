import Common.PTX.Composition.SequentialStage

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

/-- Raw finite history for a stream. Actual per-launch input images are
retained without assuming equal local allocation numbers. Source admission
checks their persistent bytes against prior actual Observer exports through
the allocation realization. There is deliberately no per-launch Consistent
field: the common rf/co witness must be able to cite actual older
descriptor writes instead of filtering out cached values in advance. This
data type by itself is not an accepted or consistent stream execution. -/
inductive SequentialTrace :
    List SequentialStage → InitialMemory → InitialMemory → Type
  | nil (initial : InitialMemory) : SequentialTrace [] initial initial
  | cons {stage : SequentialStage} {rest : List SequentialStage}
      {initial final : InitialMemory}
      (head : ObservedExecution (stage.launch initial))
      {nextIncoming : InitialMemory}
      (tail : SequentialTrace rest nextIncoming final) :
      SequentialTrace (stage::rest) initial final

namespace SequentialTrace
variable {stages : List SequentialStage} {initial final : InitialMemory}

noncomputable def snapshots {stages : List SequentialStage} {initial final : InitialMemory} : SequentialTrace stages initial final → List SequentialSnapshot
  | .nil _=>[]
  | @cons stage _ incoming _ head nextIncoming tail=>⟨stage.launch incoming,head⟩::tail.snapshots

/-- Exact raw-map handoff used by the existing fixed-layout contract API.
General allocation-normalized streams prove InputFraming instead. -/
def DirectHandoffs {stages : List SequentialStage} {initial final : InitialMemory} :
    SequentialTrace stages initial final → Prop
  | .nil _=>True
  | @cons _ _ _ _ head nextIncoming tail=>nextIncoming=head.observe ∧ tail.DirectHandoffs

/-- There is no fictitious extra input after the final actual launch.
Intermediate launch inputs are checked by resource-aware InputFraming. -/
def TerminalAligned {stages : List SequentialStage} {initial final : InitialMemory} :
    SequentialTrace stages initial final → Prop
  | .nil _=>True
  | @cons _ rest _ _ head nextIncoming tail=>
      (rest=[] → nextIncoming=head.observe) ∧ tail.TerminalAligned

/-- The first actual launch's initialization image is retained separately
from successor snapshots. Boundary private initialization still needs an
explicit history interpretation before a common memory witness is assembled. -/
noncomputable def initialImage (trace : SequentialTrace stages initial final) : InitialMemory :=
  match trace.snapshots with
  | []=>initial
  | snapshot::_=>snapshot.kernel.initial

noncomputable def locations {stages : List SequentialStage} {initial final : InitialMemory} : SequentialTrace stages initial final → List SequentialLocatedEvent
  | .nil _=>[]
  | @cons stage _ incoming _ head nextIncoming tail=>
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

/-- A synthetic output Observer denotes the completed stage's output cut,
which is supplied as the successor's persistent input at source admission.
It is not a concurrently running host/PTX load. This logical cut must precede
successor start;list position supplies no ordering and cannot substitute for
this relation. Actual CUDA end/start synchronization remains apiSW. -/
noncomputable def outputCutSW (trace : SequentialTrace stages initial final)
    (first last : Nat) : Prop :=
  ∃ left right address,trace.locate first=some left ∧ trace.locate last=some right ∧
    left.stage+1=right.stage ∧ left.snapshot.observed.execution.Complete ∧
    left.snapshot.launch.device=right.snapshot.launch.device ∧
    left.event.origin=.observer left.snapshot.launch address ∧
    (∃ operation,left.event.memory?=some operation) ∧
    right.event.origin=.boundary right.snapshot.launch ∧
    right.event.kind=.boundary .kernelStart


end SequentialTrace


end PTX.Model
