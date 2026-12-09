import Common.PTX.MemoryModel.Protocols.AsyncGroups
import Common.PTX.MemoryModel.Protocols.MBarrierProtocol
import Common.PTX.MemoryModel.Relations.ProxyOrdering

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

/-- The same issued copy owns both the control operation and its byte effects.
The byte count is part of the issue, not selected independently by a witness. -/
def bulkCompleteTxOf (g : ExecutionGraph Byte) (issue complete : Nat) : Prop :=
  ∃ point record address bytes control,
    g.asyncIssue? issue = some (point, record) ∧
    record.completion = .mbarrier address bytes ∧
    g.asyncEffectOf issue complete ∧
    g.mbarrier? complete = some control ∧ control.address = address ∧
    control.operation = .update (.completeTx bytes) none ∧
    control.semantics = .release ∧ control.scope = .cluster

/-- Provenance of implicit complete-tx operations. No relation from the issue
(or arbitrary preceding instructions) to complete-tx is introduced here.
Object state transitions are checked by MBarrierProtocol, not this record. -/
structure BulkCompletionProtocol (g : ExecutionGraph Byte) : Prop where
  present : ∀ issue point record address bytes,
    g.asyncIssue? issue = some (point, record) →
    record.completion = .mbarrier address bytes →
    ∃ complete, g.bulkCompleteTxOf issue complete
  unique : ∀ issue a b,
    g.bulkCompleteTxOf issue a → g.bulkCompleteTxOf issue b → a = b
  provenance : ∀ id event record count,
    g.event? id = some event → event.origin.asyncIdentity?.isSome →
    event.kind = .mbarrier record →
    record.operation = .update (.completeTx count) none →
    ∃ issue, g.bulkCompleteTxOf issue id

/-- A true wait observes this complete-tx in the same object lifetime and the
same completed primary phase. A conditional wait must observe that primary
phase according to the actual report/phase state; parity coincidence is not
sufficient. A relaxed successful wait can observe completion without ordering
later memory accesses. -/
def observesBulkCompletion (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (issue waitId : Nat) : Prop :=
  ∃ complete object ci wi control waitRecord wait state,
    g.bulkCompleteTxOf issue complete ∧
    mbarrierPosition matching object ci complete ∧
    mbarrierPosition matching object wi waitId ∧ ci < wi ∧
    g.mbarrier? complete = some control ∧
    g.mbarrier? waitId = some waitRecord ∧ waitRecord.operation = .wait wait ∧
    wait.success = true ∧
    (matching.state object ci).active = some state ∧
    (matching.state object ci).epoch = (matching.state object wi).epoch ∧
    (matching.state object wi).waitObservesPrimary state.primary
      (matching.selectedPhase waitId) wait

/-- §9.7.15.16.19's bulk-copy visibility pattern: the copy was requested before
a participating release arrival in its tracked phase. This is a sufficient
instruction-specific pattern, not a replacement for the complete async model. -/
def bulkRequestedBeforeRelease (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (issue waitId : Nat) : Prop :=
  ∃ complete object ci ai wi arrival control count drop tx noComplete token state,
    g.bulkCompleteTxOf issue complete ∧
    mbarrierPosition matching object ci complete ∧
    mbarrierPosition matching object ai arrival ∧
    mbarrierPosition matching object wi waitId ∧ ai < wi ∧
    g.mbarrier? arrival = some control ∧
    control.operation = .update (.arrive count drop tx noComplete) token ∧
    control.hasRelease = true ∧ g.po issue arrival ∧
    (matching.state object ci).active = some state ∧
    (matching.state object ai).active.isSome ∧
    (matching.state object ci).epoch = (matching.state object ai).epoch ∧
    (matching.state object ai).active.map MBarrierCounts.primary = some state.primary

/-- The copy's own complete-tx is a release operation. Its scope must
synchronize with the waiting thread. Unlike an ordinary participating arrive,
it need not follow the issue in program order: the issue may come after
arrive.expect_tx. The data/control link remains nontransitive. -/
def bulkReleaseCompletionInScope (g : ExecutionGraph Byte) (issue waitId : Nat) : Prop :=
  ∃ complete, g.bulkCompleteTxOf issue complete ∧ g.strong complete waitId

/-- A successful acquire on the actual completed phase publishes the data
effects of this copy. This is deliberately not a BC edge: closing a chain
issue -> data -> complete-tx transitively would incorrectly publish all
instructions before the issue (PTX §8.9.1.1). -/
def bulkAcquiringCompletion (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (effect waitId : Nat) : Prop :=
  ∃ issue record, g.asyncEffectOf issue effect ∧ (g.memory? effect).isSome ∧
    g.observesBulkCompletion matching issue waitId ∧
    g.bulkReleaseCompletionInScope issue waitId ∧
    g.mbarrier? waitId = some record ∧ record.hasAcquire = true

/-- Instruction-specific completion visibility for the accessed byte.
PTX9.4 §9.7.10.28.2 supplies the implicit async-generic fence. The same-CTA,
same-async-proxy continuation is retained as required by §8.9.5, including
a subsequent copy's data effect. Cross-CTA async destinations are NOT
admitted by this branch. The alias-aware suffix uses actual base causality;
the completion prefix is never added to its transitive closure. -/
def bulkCompletionCause (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (base : Rel Nat) (b : PhysicalByte) (effect destination : Nat) : Prop :=
  ∃ waitId ax ay,
    g.bulkAcquiringCompletion matching effect waitId ∧
    g.accessesAddress effect ax b ∧ g.accessesAddress destination ay b ∧
    g.memoryProxy effect .async ∧
    (g.memoryProxy destination .generic ∨
      (g.memoryProxy destination .async ∧ g.sameCTA effect destination)) ∧
    g.genericProxyLeg base waitId destination ax ay

theorem bulk_complete_tx_count (g : ExecutionGraph Byte) (issue complete : Nat)
    (h : g.bulkCompleteTxOf issue complete) :
    ∃ point record address bytes control,
      g.asyncIssue? issue = some (point, record) ∧
      record.completion = .mbarrier address bytes ∧
      g.mbarrier? complete = some control ∧
      control.operation = .update (.completeTx bytes) none := by
  obtain ⟨point, record, address, bytes, control, hi, hc, _, hm, _, hu, _, _⟩ := h
  exact ⟨point, record, address, bytes, control, hi, hc, hm, hu⟩

theorem bulk_completion_wait_is_true (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (issue waitId : Nat)
    (h : g.observesBulkCompletion matching issue waitId) :
    ∃ record wait, g.mbarrier? waitId = some record ∧
      record.operation = .wait wait ∧ wait.success = true := by
  obtain ⟨_, _, _, _, _, record, wait, _, _, _, _, _, _, hr, hop, hs, _⟩ := h
  exact ⟨record, wait, hr, hop, hs⟩

theorem bulk_completion_cause_has_actual_effect (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (base : Rel Nat) (b : PhysicalByte)
    (effect destination : Nat)
    (h : g.bulkCompletionCause matching base b effect destination) :
    ∃ issue event identity, g.asyncEffectOf issue effect ∧
      g.event? effect = some event ∧ event.origin.asyncIdentity? = some identity := by
  obtain ⟨waitId, ax, ay, hcompletion, _⟩ := h
  obtain ⟨issue, _, heffect, _⟩ := hcompletion
  obtain ⟨point, record, event, hi, he, hid⟩ := heffect
  exact ⟨issue, event, record.identity, ⟨point, record, event, hi, he, hid⟩, he, hid⟩

/-- A wait from the ordinary-copy group family cannot claim bulk-group
completion, even if its numeric pending count happens to match. -/
theorem required_group_respects_family (g : ExecutionGraph Byte)
    (issue waitId : Nat) (h : g.requiredGroup issue waitId) :
    ∃ point record waitPoint waitRecord,
      g.asyncIssue? issue = some (point, record) ∧
      g.asyncWait? waitId = some (waitPoint, waitRecord) ∧
      record.completion = .group waitRecord.family := by
  obtain ⟨point, record, waitPoint, waitRecord, _, hi, hw, hf, _⟩ := h
  exact ⟨point, record, waitPoint, waitRecord, hi, hw, hf⟩


/-- The .read form cannot complete a pure destination write. -/
theorem read_wait_does_not_complete_write (g : ExecutionGraph Byte)
    (effect waitId : Nat) (point : ProgramPoint) (wait : AsyncWait)
    (operation : MemoryOperation Byte)
    (hw : g.asyncWait? waitId = some (point, wait))
    (hr : wait.completion = .read)
    (hm : g.memory? effect = some operation) (hn : operation.read = none) :
    ¬ g.groupCompletionOrder effect waitId := by
  rintro ⟨issue, point', wait', operation', _, _, hw', hm', hkind⟩
  have hp : (point', wait') = (point, wait) := Option.some.inj (hw'.symm.trans hw)
  have hop : operation' = operation := Option.some.inj (hm'.symm.trans hm)
  cases hp
  subst operation'
  simp [hr, hn] at hkind

/-- Bulk waits complete async data effects and optional tensormap reads.
Completing the latter permits subsequent generic reuse of descriptor storage;
it does not refresh a future tensormap read after a generic write. -/
def bulkGroupSourceVisibleToGeneric (g : ExecutionGraph Byte) (effect : Nat) : Prop :=
  g.memoryProxy effect .async ∨
    (g.memoryProxy effect .tensormap ∧
      ∃ memory, g.memory? effect = some memory ∧ memory.kind = .load ∧
        memory.read.isSome ∧ memory.write = none)

/-- Bulk group waits publish their own data effects to the issuer. A .read
wait applies only to reads, as checked by groupCompletionOrder. The suffix
may communicate onwards through actual base synchronization and alias fences. -/
def bulkGroupCompletionCause (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (effect destination : Nat) : Prop :=
  ∃ waitId point wait ax ay,
    g.asyncWait? waitId = some (point, wait) ∧ wait.family = .bulkCopy ∧
    g.groupCompletionOrder effect waitId ∧
    g.accessesAddress effect ax b ∧ g.accessesAddress destination ay b ∧
    g.bulkGroupSourceVisibleToGeneric effect ∧ g.memoryProxy destination .generic ∧
    g.genericProxyLeg base waitId destination ax ay

/-- Observing completion does not require an acquiring wait. This distinction
is needed for the asynchronous strong-read + later acquire-fence pattern. -/
def copyCompletionObserved (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (issue effect waitId : Nat) : Prop :=
  g.asyncEffectOf issue effect ∧
    (g.groupCompletionOrder effect waitId ∨
      g.observesBulkCompletion matching issue waitId)

def asyncReleasePattern (g : ExecutionGraph Byte) (first write : Nat) : Prop :=
  ∃ issue event, g.asyncEffectOf issue write ∧
    g.strongWrite write ∧ g.po first issue ∧
    g.event? first = some event ∧ event.releaseFence

def asyncAcquirePattern (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (read last : Nat) : Prop :=
  ∃ issue waitId event, g.strongRead read ∧
    g.copyCompletionObserved matching issue read waitId ∧
    g.po waitId last ∧ g.event? last = some event ∧ event.acquireFence

def copyAwareAcquireReleaseSW (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (first last : Nat) : Prop :=
  ∃ write read,
    (g.ordinaryReleasePattern first write ∨ g.asyncReleasePattern first write) ∧
    (g.ordinaryAcquirePattern read last ∨ g.asyncAcquirePattern matching read last) ∧
    g.toByteGraph.Observation g.po write read ∧ g.strong first last

theorem async_release_has_real_issue (g : ExecutionGraph Byte)
    (first write : Nat) (h : g.asyncReleasePattern first write) :
    ∃ issue, g.asyncEffectOf issue write ∧ g.po first issue := by
  obtain ⟨issue, _, heffect, _, hpo, _⟩ := h
  exact ⟨issue, heffect, hpo⟩

theorem async_acquire_has_observed_completion (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (read last : Nat)
    (h : g.asyncAcquirePattern matching read last) :
    ∃ issue waitId, g.copyCompletionObserved matching issue read waitId ∧
      g.po waitId last := by
  obtain ⟨issue, waitId, _, _, hcompletion, hpo, _⟩ := h
  exact ⟨issue, waitId, hcompletion, hpo⟩


theorem mbarrier_has_no_memory_facet (g : ExecutionGraph Byte)
    (id : Nat) (record : MBarrierRecord) (h : g.mbarrier? id = some record) :
    g.memory? id = none := by
  unfold mbarrier? at h
  cases he : g.event? id with
  | none => simp [he] at h
  | some event =>
    cases hk : event.kind <;>
      simp_all [memory?, Event.memory?]

/-- The dangerous data/control BC shortcut is structurally unavailable. -/
theorem mbarrier_is_not_async_issue_order (g : ExecutionGraph Byte)
    (issue id : Nat) (record : MBarrierRecord)
    (h : g.mbarrier? id = some record) :
    ¬ g.asyncIssueOrder issue id := by
  intro horder
  have hn := g.mbarrier_has_no_memory_facet id record h
  have hm := horder.2.1
  simp [hn] at hm

theorem relaxed_wait_does_not_publish_bulk (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (effect waitId : Nat)
    (record : MBarrierRecord) (hrecord : g.mbarrier? waitId = some record)
    (hrelaxed : record.semantics = .relaxed) :
    ¬ g.bulkAcquiringCompletion matching effect waitId := by
  rintro ⟨_, record', _, _, _, _, hr, ha⟩
  have heq : record' = record := Option.some.inj (hr.symm.trans hrecord)
  subst record'
  cases hop : record.operation <;>
    simp [MBarrierRecord.hasAcquire, hop, hrelaxed] at ha


theorem mbarrier_issue_not_required_group (g : ExecutionGraph Byte)
    (issue waitId : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (address : ByteAddress) (bytes : Nat)
    (hi : g.asyncIssue? issue = some (point, record))
    (hc : record.completion = .mbarrier address bytes) :
    ¬ g.requiredGroup issue waitId := by
  rintro ⟨p, r, _, wr, _, hi', _, hgroup, _⟩
  have heq : (p, r) = (point, record) := Option.some.inj (hi'.symm.trans hi)
  cases heq
  rw [hc] at hgroup
  cases hgroup

/-- A TMA descriptor-read suboperation may complete in a bulk group without
completing its data transfer, whose distinct identity uses mbarrier. -/
theorem mbarrier_effect_not_group_completed (g : ExecutionGraph Byte)
    (rules : g.AsyncIdentityRules) (issue effect waitId : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord)
    (address : ByteAddress) (bytes : Nat)
    (hi : g.asyncIssue? issue = some (point, record))
    (hc : record.completion = .mbarrier address bytes)
    (heffect : g.asyncEffectOf issue effect) :
    ¬ g.groupCompletionOrder effect waitId := by
  rintro ⟨other, _, _, _, hrequired, hother, _⟩
  have heq := g.async_effect_has_unique_issue rules issue other effect heffect hother
  subst other
  exact g.mbarrier_issue_not_required_group issue waitId point record address bytes hi hc hrequired


/-- Visibility follows the release on this very copy's implicit completion.
No issue-before-arrive premise or arbitrary issuer prefix is published. -/
theorem bulk_acquire_from_implicit_release (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (issue effect complete waitId : Nat)
    (record : MBarrierRecord)
    (heffect : g.asyncEffectOf issue effect)
    (hmemory : (g.memory? effect).isSome)
    (hobserved : g.observesBulkCompletion matching issue waitId)
    (hcomplete : g.bulkCompleteTxOf issue complete)
    (hscope : g.strong complete waitId)
    (hwait : g.mbarrier? waitId = some record)
    (hacquire : record.hasAcquire = true) :
    g.bulkAcquiringCompletion matching effect waitId := by
  exact ⟨issue, record, heffect, hmemory, hobserved,
    ⟨complete, hcomplete, hscope⟩, hwait, hacquire⟩

theorem bulk_acquiring_completion_has_scoped_release (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (effect waitId : Nat)
    (h : g.bulkAcquiringCompletion matching effect waitId) :
    ∃ issue complete, g.asyncEffectOf issue effect ∧
      g.bulkCompleteTxOf issue complete ∧ g.strong complete waitId := by
  obtain ⟨issue, _, heffect, _, _, hscoped, _, _⟩ := h
  obtain ⟨complete, hcomplete, hscope⟩ := hscoped
  exact ⟨issue, complete, heffect, hcomplete, hscope⟩

theorem bulkCompletionCause_mono (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) {base larger : Rel Nat}
    (hbase : Rel.Subset base larger) {b : PhysicalByte} {x y : Nat}
    (h : g.bulkCompletionCause matching base b x y) :
    g.bulkCompletionCause matching larger b x y := by
  obtain ⟨waitId, ax, ay, hc, hx, hy, hpx, hpy, hleg⟩ := h
  exact ⟨waitId, ax, ay, hc, hx, hy, hpx, hpy, g.genericProxyLeg_mono hbase hleg⟩

theorem bulkGroupCompletionCause_mono (g : ExecutionGraph Byte)
    {base larger : Rel Nat} (hbase : Rel.Subset base larger)
    {b : PhysicalByte} {x y : Nat}
    (h : g.bulkGroupCompletionCause base b x y) :
    g.bulkGroupCompletionCause larger b x y := by
  obtain ⟨waitId, point, wait, ax, ay, hw, hf, hc, hx, hy, hpx, hpy, hleg⟩ := h
  exact ⟨waitId, point, wait, ax, ay, hw, hf, hc, hx, hy, hpx, hpy,
    g.genericProxyLeg_mono hbase hleg⟩


theorem unsuccessful_wait_does_not_publish_bulk (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (effect waitId : Nat)
    (record : MBarrierRecord) (wait : MBarrierWaitRecord)
    (hrecord : g.mbarrier? waitId = some record)
    (hop : record.operation = .wait wait) (hfailed : wait.success = false) :
    ¬ g.bulkAcquiringCompletion matching effect waitId := by
  rintro ⟨_, record', _, _, _, _, hr, ha⟩
  have heq : record' = record := Option.some.inj (hr.symm.trans hrecord)
  subst record'
  simp [MBarrierRecord.hasAcquire, hop, hfailed] at ha


/-- §9.7.10.28.6.2 explicitly includes tensor-map reads in a .read wait.
Their following generic overwrite must not be read by the already completed
descriptor operation. This rule changes no generic-to-tensormap cache path. -/
theorem completed_tensor_map_read_before_generic_reuse (g : ExecutionGraph Byte)
    (base : Rel Nat) (b : PhysicalByte) (read waitId destination : Nat)
    (point : ProgramPoint) (wait : AsyncWait) (memory : MemoryOperation Byte)
    (ar ad : ByteAddress)
    (hw : g.asyncWait? waitId = some (point, wait)) (hf : wait.family = .bulkCopy)
    (hc : g.groupCompletionOrder read waitId)
    (hr : g.memory? read = some memory)
    (hload : memory.kind = .load) (hreads : memory.read.isSome) (hn : memory.write = none)
    (hp : g.memoryProxy read .tensormap) (hd : g.memoryProxy destination .generic)
    (har : g.accessesAddress read ar b) (had : g.accessesAddress destination ad b)
    (hleg : g.genericProxyLeg base waitId destination ar ad) :
    g.bulkGroupCompletionCause base b read destination := by
  exact ⟨waitId,point,wait,ar,ad,hw,hf,hc,har,had,
    Or.inr ⟨hp,memory,hr,hload,hreads,hn⟩,hd,hleg⟩

end ExecutionGraph
end PTX.Model
