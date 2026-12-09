import Common.PTX.Syntax.SpecialRegisterTypes
import Common.PTX.MemoryModel.ByteGraph
import Common.PTX.Syntax.ShuffleTypes
import Common.PTX.Syntax.AsyncTypes
import Common.PTX.Syntax.MBarrierTypes
import Common.PTX.Syntax.MmaTypes
import Common.PTX.Syntax.LdMatrixTypes
import Common.PTX.Syntax.WgmmaTypes

namespace PTX.Model
universe u

/-- Dynamic identity and ordering are separate. Slots distinguish events;
phases order only the stages prescribed by one instruction. Equal phases do
not impose an order. A future vector decomposition must retain the ISA
element-order choices rather than infer ordering from the enumeration. -/
structure ProgramPoint where
  thread : ThreadId
  instruction : Nat
  slot : Nat
  phase : Nat
  deriving DecidableEq, Repr

def ProgramPoint.before (p q : ProgramPoint) : Prop :=
  p.thread = q.thread ∧
    (p.instruction < q.instruction ∨
      p.instruction = q.instruction ∧ p.phase < q.phase)

theorem ProgramPoint.before_irreflexive (p : ProgramPoint) : ¬ p.before p := by
  simp only [before]
  omega

theorem ProgramPoint.before_trans {p q r : ProgramPoint}
    (hpq : p.before q) (hqr : q.before r) : p.before r := by
  exact ⟨hpq.1.trans hqr.1, by
    have h := hpq.2
    have k := hqr.2
    omega⟩

/-- Asynchronous operations retain their issuing instruction identity but are
not placed in that thread's program order. Observers are logical agents. -/
inductive EventOrigin where
  | program (point : ProgramPoint)
  | asynchronous (issuer : ThreadId) (instruction agent slot : Nat)
  | observer (launch : LaunchId) (address : ByteAddress)
  | boundary (launch : LaunchId)
  deriving DecidableEq, Repr

def EventOrigin.programPoint : EventOrigin → Option ProgramPoint
  | .program p => some p
  | _ => none

def EventOrigin.participant : EventOrigin → Participant
  | .program p => .gpuThread p.thread
  | .asynchronous t _ _ _ => .gpuThread t
  | .observer launch _ | .boundary launch => .observer launch

inductive FenceSemantics where
  | acquire | release | acqRel | sc
  deriving DecidableEq, Repr

def FenceSemantics.hasAcquire : FenceSemantics → Bool
  | .acquire | .acqRel | .sc => true
  | _ => false

def FenceSemantics.hasRelease : FenceSemantics → Bool
  | .release | .acqRel | .sc => true
  | _ => false

/-- Proxy fences retain direction, scope, state-space and range. The
bidirectional async form has no scope qualifier (PTX 9.4 §9.7.15.4). -/
inductive ProxyFenceMode where
  | bidirectional | release | acquire
  deriving DecidableEq, Repr

inductive ProxyFenceDomain where
  | all
  | global (device : Nat)
  | sharedCTA (owner : CTAId)
  | sharedCluster (owner : ClusterId)
  deriving DecidableEq, Repr

def ProxyFenceDomain.covers (domain : ProxyFenceDomain) (address : ByteAddress) : Prop :=
  match domain, address.space with
  | .all, _ => True
  | .global device, .global owner => device = owner
  | .sharedCTA owner, .shared target => owner = target
  | .sharedCluster owner, .shared target => owner = target.cluster
  | _, _ => False

instance (domain : ProxyFenceDomain) (address : ByteAddress) :
    Decidable (domain.covers address) := by
  rcases address with ⟨space, offset⟩
  cases domain <;> cases space <;>
    simp only [ProxyFenceDomain.covers] <;> infer_instance

structure ProxyFence where
  source : Proxy
  destination : Proxy
  mode : ProxyFenceMode
  scope : Option Scope
  domain : ProxyFenceDomain
  range : Option Footprint

def ProxyFence.permits (fence : ProxyFence) (source destination : Proxy) : Prop :=
  (fence.source = source ∧ fence.destination = destination) ∨
    (fence.mode = .bidirectional ∧ fence.destination = source ∧ fence.source = destination)

instance (fence : ProxyFence) (source destination : Proxy) :
    Decidable (fence.permits source destination) := by
  unfold ProxyFence.permits
  infer_instance

def ProxyFence.scopeAllows (fence : ProxyFence) (issuer target : Participant) : Prop :=
  fence.mode = .bidirectional ∨
    ∃ scope, fence.scope = some scope ∧ scope.includesParticipant issuer target

def ProxyFence.coversAddress (fence : ProxyFence) (address : ByteAddress) : Prop :=
  fence.domain.covers address ∧
    match fence.range with
    | none => True
    | some range => range.contains address

instance (fence : ProxyFence) (address : ByteAddress) :
    Decidable (fence.coversAddress address) := by
  unfold ProxyFence.coversAddress
  cases fence.range <;> infer_instance

/-- Implemented fence forms, including the resolved ownership of state-space
qualifiers. Directional acquire ranges are exactly 128 global bytes. -/
def ProxyFence.supportedFor (fence : ProxyFence) (thread : ThreadId) : Prop :=
  match fence.mode with
  | .bidirectional =>
      fence.source = .generic ∧ fence.destination = .async ∧
      fence.scope = none ∧ fence.range = none ∧
      (fence.domain = .all ∨ fence.domain = .global thread.cta.cluster.device ∨
        fence.domain = .sharedCTA thread.cta ∨ fence.domain = .sharedCluster thread.cta.cluster)
  | .release =>
      fence.source = .generic ∧ fence.destination = .tensormap ∧
      (∃ scope, fence.scope = some scope) ∧
      fence.domain = .global thread.cta.cluster.device ∧ fence.range = none
  | .acquire =>
      fence.source = .generic ∧ fence.destination = .tensormap ∧
      fence.domain = .global thread.cta.cluster.device ∧
      ∃ scope range, fence.scope = some scope ∧ fence.range = some range ∧
        range.size = 128 ∧ range.space = .global thread.cta.cluster.device


structure BarrierUse where
  resource : Nat
  count : Option Nat
  aligned : Bool := true

inductive BoundaryKind where
  | kernelStart | kernelEnd | synchronizedObservation
  deriving DecidableEq, Repr

/-- Ordinary event vocabulary. Collective and async protocols add their own
typed events before the complete consistency predicate is assembled. -/
inductive EventKind (Byte : Type u) where
  | memory (operation : MemoryOperation Byte)
  | fence (semantics : FenceSemantics) (scope : Scope)
  | proxyFence (fence : ProxyFence)
  | aliasFence
  | barrierArrive (use : BarrierUse)
  | barrierReturn (use : BarrierUse)
  | ldMatrix (record : LdMatrixRecord)
  | wgmmaControl (record : WgmmaControlRecord)
  | wgmmaIssue (n : WgmmaN) (record : WgmmaIssueRecord n)
  | mma16816 (record : Mma16816Record)
  | mbarrier (record : MBarrierRecord)
  | asyncIssue (record : AsyncIssueRecord)
  | asyncCommit (family : AsyncFamily)
  | asyncWait (wait : AsyncWait)
  | shuffle (record : ShuffleRecord)
  | placementRead (record : PlacementReadRecord)
  | threadStart
  | threadExit
  | boundary (kind : BoundaryKind)

structure Event (Byte : Type u) where
  origin : EventOrigin
  kind : EventKind Byte

namespace Event
variable {Byte : Type u}
def memory? (e : Event Byte) : Option (MemoryOperation Byte) :=
  match e.kind with
  | .memory m => some m
  | _ => none

def programPoint (e : Event Byte) : Option ProgramPoint := e.origin.programPoint

def ownershipOK (e : Event Byte) : Prop :=
  ∀ m, e.memory? = some m → m.issuer = e.origin.participant
end Event

/-- Finite event graph. No fixed limit on threads, instructions or events. -/
structure ExecutionGraph (Byte : Type u) where
  events : List (Event Byte)
  layout : Layout
  initial : PhysicalByte → Byte
  rf : PhysicalByte → WriteSource → Nat → Prop
  co : PhysicalByte → WriteSource → WriteSource → Prop
  sc : Rel Nat
  /-- Original per-event address interpretation for composed launches. -/
  eventLayouts : Option (Nat → Layout) := none

namespace ExecutionGraph
variable {Byte : Type u}
@[simp] def layoutAt (g : ExecutionGraph Byte) (id : Nat) : Layout :=
  match g.eventLayouts with
  | none=>g.layout
  | some contexts=>contexts id

theorem layoutAt_of_fixed (g : ExecutionGraph Byte) (fixed : g.eventLayouts=none) (id : Nat) :
    g.layoutAt id=g.layout := by
  simp only [layoutAt,fixed]

def event? (g : ExecutionGraph Byte) (id : Nat) : Option (Event Byte) :=
  g.events[id]?

def memory? (g : ExecutionGraph Byte) (id : Nat) : Option (MemoryOperation Byte) :=
  (g.event? id).bind Event.memory?

def programPoint (g : ExecutionGraph Byte) (id : Nat) : Option ProgramPoint :=
  (g.event? id).bind Event.programPoint

def po (g : ExecutionGraph Byte) (x y : Nat) : Prop :=
  ∃ p q, g.programPoint x = some p ∧
    g.programPoint y = some q ∧ p.before q

def toByteGraph (g : ExecutionGraph Byte) : ByteGraph Byte :=
  ⟨g.layout, g.initial, g.memory?, g.rf, g.co,g.eventLayouts⟩

def eventOwnership (g : ExecutionGraph Byte) : Prop :=
  ∀ id e, g.event? id = some e → e.ownershipOK

def uniqueProgramPoints (g : ExecutionGraph Byte) : Prop :=
  ∀ x y p, g.programPoint x = some p → g.programPoint y = some p → x = y

theorem po_irreflexive (g : ExecutionGraph Byte) : Rel.Irreflexive g.po := by
  intro x hx
  obtain ⟨p, q, hp, hq, h⟩ := hx
  have heq : p = q := Option.some.inj (hp.symm.trans hq)
  subst q
  exact p.before_irreflexive h

theorem po_transitive (g : ExecutionGraph Byte) : Rel.Transitive g.po := by
  intro x y z hxy hyz
  obtain ⟨p, q, hp, hq, hpq⟩ := hxy
  obtain ⟨q', r, hq', hr, hqr⟩ := hyz
  have heq : q = q' := Option.some.inj (hq.symm.trans hq')
  subst q'
  exact ⟨p, r, hp, hr, ProgramPoint.before_trans hpq hqr⟩

theorem po_acyclic (g : ExecutionGraph Byte) : Rel.Acyclic g.po := by
  intro x hx
  exact g.po_irreflexive x (Rel.tc_of_transitive g.po_transitive hx)

theorem uniqueProgramPoints_of_filterMap_nodup (g : ExecutionGraph Byte)
    (hn : (g.events.filterMap Event.programPoint).Nodup) :
    g.uniqueProgramPoints := by
  have hpairs := List.pairwise_filterMap.mp
    (show List.Pairwise (fun p q : ProgramPoint => p ≠ q)
      (g.events.filterMap Event.programPoint) from hn)
  intro x y p hx hy
  cases hxe : g.event? x with
  | none => simp [programPoint,hxe] at hx
  | some ex =>
    cases hye : g.event? y with
    | none => simp [programPoint,hye] at hy
    | some ey =>
      simp only [programPoint,hxe,Option.bind_some] at hx
      simp only [programPoint,hye,Option.bind_some] at hy
      obtain ⟨hxb,hxval⟩ := List.getElem?_eq_some_iff.mp hxe
      obtain ⟨hyb,hyval⟩ := List.getElem?_eq_some_iff.mp hye
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hbad := hpairs.rel_getElem_of_lt hxb hyb hlt
        rw [hxval,hyval] at hbad
        exact hbad p hx p hy rfl
      · have hbad := hpairs.rel_getElem_of_lt hyb hxb hgt
        rw [hyval,hxval] at hbad
        exact hbad p hy p hx rfl


end ExecutionGraph
end PTX.Model
