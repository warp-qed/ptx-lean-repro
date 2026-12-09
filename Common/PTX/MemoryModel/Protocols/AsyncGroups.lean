import Common.PTX.MemoryModel.Relations.Ordering

namespace PTX.Model

def EventOrigin.asyncIdentity? : EventOrigin → Option AsyncIdentity
  | .asynchronous issuer instruction agent _ => some ⟨issuer, instruction, agent⟩
  | _ => none

namespace ExecutionGraph
universe u
variable {Byte : Type u}

def asyncIssue? (g : ExecutionGraph Byte) (id : Nat) :
    Option (ProgramPoint × AsyncIssueRecord) :=
  match g.event? id with
  | none => none
  | some event => match event.origin, event.kind with
    | .program point, .asyncIssue record => some (point, record)
    | _, _ => none

def asyncWait? (g : ExecutionGraph Byte) (id : Nat) :
    Option (ProgramPoint × AsyncWait) :=
  match g.event? id with
  | none => none
  | some event => match event.origin, event.kind with
    | .program point, .asyncWait wait => some (point, wait)
    | _, _ => none

def isCommit (g : ExecutionGraph Byte) (id : Nat) (family : AsyncFamily) : Prop :=
  ∃ event point, g.event? id = some event ∧ event.origin = .program point ∧
    event.kind = .asyncCommit family

/-- Group rank is derived from the issuing thread's actual dynamic history.
List event IDs serve only as an enumeration; po decides which commits count. -/
noncomputable def commitsBefore (g : ExecutionGraph Byte)
    (family : AsyncFamily) (id : Nat) : Nat := by
  classical
  exact ((List.range g.events.length).filter
    (fun commit => decide (g.isCommit commit family ∧ g.po commit id))).length

def firstCommit (g : ExecutionGraph Byte) (family : AsyncFamily)
    (issue commit : Nat) : Prop :=
  g.isCommit commit family ∧ g.po issue commit ∧
  ¬ ∃ middle, g.isCommit middle family ∧ g.po issue middle ∧ g.po middle commit

/-- N most recent committed groups may remain pending. Uncommitted issues do
not acquire an artificial completion edge at wait_group. wait_all emits a
commit followed by wait_group 0 in the instruction machine. -/
def requiredGroup (g : ExecutionGraph Byte) (issue wait : Nat) : Prop :=
  ∃ point record waitPoint waitRecord commit,
    g.asyncIssue? issue = some (point, record) ∧
    g.asyncWait? wait = some (waitPoint, waitRecord) ∧
    record.completion = .group waitRecord.family ∧
    g.firstCommit waitRecord.family issue commit ∧ g.po commit wait ∧
    g.commitsBefore waitRecord.family commit + waitRecord.pending <
      g.commitsBefore waitRecord.family wait

def asyncEffectOf (g : ExecutionGraph Byte) (issue effect : Nat) : Prop :=
  ∃ point record event, g.asyncIssue? issue = some (point, record) ∧
    g.event? effect = some event ∧
    event.origin.asyncIdentity? = some record.identity

/-- Copy data events are ordered after their issue but remain outside po.
WGMMA is explicitly excluded by PTX 9.4 §8.9.1.1; its register/memory ordering
needs wgmma.fence. A bulk complete-tx control event is not a data event and
must not gain a transitive predecessor edge from the issuing thread. -/
def asyncIssueOrder (g : ExecutionGraph Byte) (issue effect : Nat) : Prop :=
  g.asyncEffectOf issue effect ∧
  (g.memory? effect).isSome ∧
  ∃ point record, g.asyncIssue? issue = some (point, record) ∧
    record.completion ≠ .group .wgmma

/-- A bulk read-only wait orders source reads, not destination writes.
The WGMMA register-completion constraints are added separately. -/
def groupCompletionOrder (g : ExecutionGraph Byte) (effect wait : Nat) : Prop :=
  ∃ issue point waitRecord operation,
    g.requiredGroup issue wait ∧ g.asyncEffectOf issue effect ∧
    g.asyncWait? wait = some (point, waitRecord) ∧
    g.memory? effect = some operation ∧
    (waitRecord.completion = .full ∨
      waitRecord.completion = .read ∧ operation.read.isSome)

/-- This validates identities only. Transfer payload construction, mbarrier
phases and collective protocols are independent required components. -/
structure AsyncIdentityRules (g : ExecutionGraph Byte) : Prop where
  issueOwner : ∀ id point record, g.asyncIssue? id = some (point, record) →
    record.identity.issuer = point.thread ∧
    record.identity.instruction = point.instruction
  unique : ∀ a b p q ra rb,
    g.asyncIssue? a = some (p, ra) → g.asyncIssue? b = some (q, rb) →
    ra.identity = rb.identity → a = b
  knownEffect : ∀ id event identity,
    g.event? id = some event → event.origin.asyncIdentity? = some identity →
    ∃ issue, g.asyncEffectOf issue id

theorem async_has_no_programPoint (g : ExecutionGraph Byte)
    (id : Nat) (event : Event Byte) (issuer : ThreadId) (instruction agent slot : Nat)
    (he : g.event? id = some event)
    (ho : event.origin = .asynchronous issuer instruction agent slot) :
    g.programPoint id = none := by
  simp [programPoint, he, Event.programPoint, ho, EventOrigin.programPoint]

theorem async_not_in_po (g : ExecutionGraph Byte)
    (id : Nat) (event : Event Byte) (issuer : ThreadId) (instruction agent slot : Nat)
    (he : g.event? id = some event)
    (ho : event.origin = .asynchronous issuer instruction agent slot) :
    (∀ other, ¬ g.po id other) ∧ (∀ other, ¬ g.po other id) := by
  have hn := g.async_has_no_programPoint id event issuer instruction agent slot he ho
  constructor
  · intro other h
    obtain ⟨p, q, hp, _, _⟩ := h
    simp [hn] at hp
  · intro other h
    obtain ⟨p, q, _, hq, _⟩ := h
    simp [hn] at hq


/-- Two suboperations of one PTX instruction may use different agent IDs.
Their effects cannot be reassigned to each other's completion domains. -/
theorem async_effect_has_unique_issue (g : ExecutionGraph Byte)
    (rules : g.AsyncIdentityRules) (a b effect : Nat)
    (ha : g.asyncEffectOf a effect) (hb : g.asyncEffectOf b effect) : a = b := by
  obtain ⟨p, ra, ea, hia, hea, hida⟩ := ha
  obtain ⟨q, rb, eb, hib, heb, hidb⟩ := hb
  have he : ea = eb := Option.some.inj (hea.symm.trans heb)
  subst eb
  have hid : ra.identity = rb.identity := Option.some.inj (hida.symm.trans hidb)
  exact rules.unique a b p q ra rb hia hib hid


/-- PTX §8.9.1.1 excludes WGMMA data from automatic issue ordering. -/
theorem wgmma_has_no_automatic_issue_order (g : ExecutionGraph Byte)
    (issue effect : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (hi : g.asyncIssue? issue = some (point, record))
    (hc : record.completion = .group .wgmma) :
    ¬ g.asyncIssueOrder issue effect := by
  rintro ⟨_, _, p, r, hi', hnot⟩
  have heq : (p, r) = (point, record) := Option.some.inj (hi'.symm.trans hi)
  cases heq
  exact hnot hc

end ExecutionGraph
end PTX.Model
