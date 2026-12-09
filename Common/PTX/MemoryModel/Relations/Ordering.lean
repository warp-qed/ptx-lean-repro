import Common.PTX.Events.Event
import Common.PTX.MemoryModel.Relations.Communication

namespace PTX.Model
universe u

namespace Event
variable {Byte : Type u}

def scope? (e : Event Byte) : Option Scope :=
  match e.kind with
  | .memory m => m.attributes.effectiveScope
  | .fence _ s => some s
  | .mbarrier record => some record.scope
  | .proxyFence f => f.scope
  | .barrierArrive _ | .barrierReturn _ => some .cta
  | _ => none

def proxy (e : Event Byte) : Proxy :=
  match e.kind with
  | .memory m => m.attributes.proxy
  | _ => .generic

def hasRelease (e : Event Byte) : Bool :=
  match e.kind with
  | .memory m => m.attributes.semantics == .release ||
      m.attributes.semantics == .acqRel
  | .fence sem _ => sem.hasRelease
  | .mbarrier record => record.hasRelease
  | _ => false

def hasAcquire (e : Event Byte) : Bool :=
  match e.kind with
  | .memory m => m.kind != .reduction &&
      (m.attributes.semantics == .acquire || m.attributes.semantics == .acqRel)
  | .fence sem _ => sem.hasAcquire
  | .mbarrier record => record.hasAcquire
  | _ => false

def releaseFence (e : Event Byte) : Prop :=
  ∃ sem scope, e.kind = .fence sem scope ∧ sem.hasRelease = true

def acquireFence (e : Event Byte) : Prop :=
  ∃ sem scope, e.kind = .fence sem scope ∧ sem.hasAcquire = true

def scFence (e : Event Byte) : Prop :=
  ∃ scope, e.kind = .fence .sc scope

def strongWrite (e : Event Byte) : Prop :=
  ∃ m access s, e.memory? = some m ∧ m.write = some access ∧
    m.attributes.effectiveScope = some s

def strongRead (e : Event Byte) : Prop :=
  ∃ m access s, e.memory? = some m ∧ m.read = some access ∧
    m.kind ≠ .reduction ∧ m.attributes.effectiveScope = some s

def morallyStrong (po : Rel Nat) (x y : Nat) (e f : Event Byte) : Prop :=
  match e.memory?, f.memory? with
  | some m, some n => m.morallyStrong po x y n
  | _, _ =>
      (po x y ∨ po y x ∨ ∃ sx sy, e.scope? = some sx ∧ f.scope? = some sy ∧
        sx.includesParticipant e.origin.participant f.origin.participant ∧
        sy.includesParticipant f.origin.participant e.origin.participant) ∧
      e.proxy = f.proxy
end Event

/-- Generation numbers are chosen by a consistency witness and checked by the
barrier protocol; they are not a guessed fixed execution schedule. -/
structure BarrierMatching where
  generation : Nat → Nat

namespace ExecutionGraph
variable {Byte : Type u}

def strong (g : ExecutionGraph Byte) (x y : Nat) : Prop :=
  ∃ e f, g.event? x = some e ∧ g.event? y = some f ∧
    e.morallyStrong g.po x y f

def strongWrite (g : ExecutionGraph Byte) (w : Nat) : Prop :=
  ∃ e, g.event? w = some e ∧ e.strongWrite

def strongRead (g : ExecutionGraph Byte) (r : Nat) : Prop :=
  ∃ e, g.event? r = some e ∧ e.strongRead

def isSC (g : ExecutionGraph Byte) (f : Nat) : Prop :=
  ∃ e, g.event? f = some e ∧ e.scFence

/-- SC generators are acyclic, connect actual SC fences, and compare every
morally strong pair. The ISA does not require every ordered pair itself to
be morally strong. Their transitive closure is the partial order. No
Fence-SC axiom is added, following the paper's explicit omission. -/
def SCStructure (g : ExecutionGraph Byte) : Prop :=
  Rel.Acyclic g.sc ∧
  (∀ x y, g.sc x y → g.isSC x ∧ g.isSC y) ∧
  (∀ x y, x ≠ y → g.isSC x → g.isSC y → g.strong x y →
    g.sc x y ∨ g.sc y x)

/-- Ordinary portions of §8.8. Async release/acquire patterns are added by the
async protocol layer; this definition is not yet the full pattern predicate. -/
def ordinaryReleasePattern (g : ExecutionGraph Byte) (first w : Nat) : Prop :=
  (first = w ∧ g.strongWrite w ∧
    ∃ e, g.event? first = some e ∧ e.hasRelease = true) ∨
  (g.po first w ∧ g.strongWrite w ∧
    ((∃ e, g.event? first = some e ∧ e.releaseFence) ∨
      (g.strong first w ∧ ∃ e m a, g.event? first = some e ∧
        e.memory? = some m ∧ m.write = some a ∧ e.hasRelease = true)))

def ordinaryAcquirePattern (g : ExecutionGraph Byte) (r last : Nat) : Prop :=
  (r = last ∧ g.strongRead r ∧
    ∃ e, g.event? last = some e ∧ e.hasAcquire = true) ∨
  (g.po r last ∧ g.strongRead r ∧
    ((∃ e, g.event? last = some e ∧ e.acquireFence) ∨
      (g.strong r last ∧ ∃ e m a, g.event? last = some e ∧
        e.memory? = some m ∧ m.read = some a ∧ e.hasAcquire = true)))

def acquireReleaseSW (g : ExecutionGraph Byte) (first last : Nat) : Prop :=
  ∃ w r, g.ordinaryReleasePattern first w ∧
    g.ordinaryAcquirePattern r last ∧
    g.toByteGraph.Observation g.po w r ∧ g.strong first last

def barrierSW (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (arr ret : Nat) : Prop :=
  ∃ a b p q ua ub, g.event? arr = some a ∧ g.event? ret = some b ∧
    a.origin = .program p ∧ b.origin = .program q ∧
    a.kind = .barrierArrive ua ∧ b.kind = .barrierReturn ub ∧
    p.thread.cta = q.thread.cta ∧ ua.resource = ub.resource ∧
    matching.generation arr = matching.generation ret

/-- API edges for a single launch and its synthetic completion observer.
Stream-to-stream/launch composition is handled by the pipeline layer. -/
def completionSW (g : ExecutionGraph Byte) (x y : Nat) : Prop :=
  (∃ a b p launch, g.event? x = some a ∧ g.event? y = some b ∧
    a.origin = .program p ∧ a.kind = .threadExit ∧
    b.origin = .boundary launch ∧ b.kind = .boundary .kernelEnd ∧
    p.thread.launch = launch) ∨
  (∃ a b launch addr, g.event? x = some a ∧ g.event? y = some b ∧
    a.origin = .boundary launch ∧ a.kind = .boundary .kernelEnd ∧
    b.origin = .observer launch addr ∧ (∃ m, b.memory? = some m)) ∨
  (∃ a b p launch, g.event? x = some a ∧ g.event? y = some b ∧
    a.origin = .boundary launch ∧ a.kind = .boundary .kernelStart ∧
    b.origin = .program p ∧ b.kind = .threadStart ∧ p.thread.launch = launch) ∨
  (∃ a b thread instruction agent slot launch,
    g.event? x = some a ∧ g.event? y = some b ∧
    a.origin = .asynchronous thread instruction agent slot ∧
    b.origin = .boundary launch ∧ b.kind = .boundary .kernelEnd ∧
    thread.launch = launch)

/-- Ordinary synchronization component. Not used as a complete Consistent
predicate until all async, collective, proxy and matching rules are present. -/
def ordinarySW (g : ExecutionGraph Byte) (matching : BarrierMatching) (x y : Nat) : Prop :=
  g.sc x y ∨ g.barrierSW matching x y ∨
    g.acquireReleaseSW x y ∨ g.completionSW x y

def ordinaryBaseCausality (g : ExecutionGraph Byte) (matching : BarrierMatching) : Rel Nat :=
  Rel.TC (Rel.union g.po (g.ordinarySW matching))

theorem po_into_ordinary_base (g : ExecutionGraph Byte) (matching : BarrierMatching)
    {x y : Nat} (h : g.po x y) : g.ordinaryBaseCausality matching x y :=
  Rel.TC.edge (Or.inl h)

theorem sw_into_ordinary_base (g : ExecutionGraph Byte) (matching : BarrierMatching)
    {x y : Nat} (h : g.ordinarySW matching x y) :
    g.ordinaryBaseCausality matching x y :=
  Rel.TC.edge (Or.inr h)

theorem ordinary_base_transitive (g : ExecutionGraph Byte) (matching : BarrierMatching) :
    Rel.Transitive (g.ordinaryBaseCausality matching) := by
  intro x y z h k
  exact Rel.tc_trans h k

end ExecutionGraph
end PTX.Model
