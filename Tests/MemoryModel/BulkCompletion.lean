import Common.PTX.MemoryModel.Relations.WgmmaOrdering

namespace PTX.Tests.BulkCompletion
open PTX.Model

def cta : CTAId := ⟨⟨0, 0, 0⟩, 0⟩
def thread : ThreadId := ⟨cta, 0, ⟨0, by decide⟩⟩
def point (instruction : Nat) : ProgramPoint := ⟨thread, instruction, 0, 0⟩
def barrierAddress : ByteAddress := ⟨.shared cta, 0⟩
def barrierObject : PhysicalByte := ⟨1, 0⟩
def sharedByte : PhysicalByte := ⟨1, 32⟩
def sharedAddress : ByteAddress := ⟨.shared cta, 32⟩

def initRecord : MBarrierRecord :=
  ⟨barrierAddress, .relaxed, .cta, .initialize .v0 1⟩
def arrival : MBarrierRecord :=
  ⟨barrierAddress, .release, .cta, .update (.arrive 1 false 16 false) none⟩
def completion : MBarrierRecord :=
  ⟨barrierAddress, .release, .cluster, .update (.completeTx 16) none⟩
def success : MBarrierWaitRecord := ⟨.primary, .parity 0, true, none⟩
def waiting : MBarrierRecord :=
  ⟨barrierAddress, .acquire, .cta, .wait success⟩

/-- Only the opaque control object is updated sequentially. Each transition
below is independently proved successful, so getD cannot hide an error. -/
def controlStep (life : MBarrierLife) (record : MBarrierRecord) : MBarrierLife :=
  (life.apply 0 record.operation).toOption.getD MBarrierLife.initial

def lifeAt : Nat → MBarrierLife
  | 0 => MBarrierLife.initial
  | 1 => controlStep MBarrierLife.initial initRecord
  | 2 => controlStep (controlStep MBarrierLife.initial initRecord) arrival
  | _ => controlStep
      (controlStep (controlStep MBarrierLife.initial initRecord) arrival) completion

def source : MemoryAccess (BitVec 8) :=
  ⟨⟨.global 0, 0, 16, by decide, by decide⟩, fun _ => 7⟩
def destination (value : BitVec 8) : MemoryAccess (BitVec 8) :=
  ⟨⟨.shared cta, 32, 16, by decide, by decide⟩, fun _ => value⟩
def issue : AsyncIssueRecord := ⟨⟨thread, 2, 0⟩, .mbarrier barrierAddress 16⟩
def issueEvent : Event (BitVec 8) := ⟨.program (point 2), .asyncIssue issue⟩
def completeEvent : Event (BitVec 8) :=
  ⟨.asynchronous thread 2 0 2, .mbarrier completion⟩
def waitEvent : Event (BitVec 8) := ⟨.program (point 3), .mbarrier waiting⟩
def sourceOperation : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread, .load, ⟨.weak, none, .async⟩, some source, none⟩
def sourceEvent : Event (BitVec 8) :=
  ⟨.asynchronous thread 2 0 0, .memory sourceOperation⟩
def writeOperation : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread, .store, ⟨.weak, none, .async⟩, none, some (destination 7)⟩
def writeEvent : Event (BitVec 8) :=
  ⟨.asynchronous thread 2 0 1, .memory writeOperation⟩
def readOperation (value : BitVec 8) : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread, .load, ⟨.weak, none, .generic⟩, some (destination value), none⟩
def readEvent (value : BitVec 8) : Event (BitVec 8) :=
  ⟨.program (point 4), .memory (readOperation value)⟩

abbrev RF := PhysicalByte → WriteSource → Nat → Prop

def layout (address : ByteAddress) : Option PhysicalByte :=
  match address.space with
  | .global 0 => some ⟨0, address.offset.toNat⟩
  | .shared owner => if owner = cta then some ⟨1, address.offset.toNat⟩ else none
  | _ => none

def graph (value : BitVec 8) (rf : RF) : ExecutionGraph (BitVec 8) :=
  { events := [⟨.program (point 0), .mbarrier initRecord⟩,
      ⟨.program (point 1), .mbarrier arrival⟩, issueEvent,
      sourceEvent, writeEvent, completeEvent, waitEvent, readEvent value]
    layout := layout
    initial := fun byte => if byte.allocation = 0 then 7 else 0
    rf := rf
    co := fun byte s t => byte.allocation = 1 ∧
      32 ≤ byte.offset ∧ byte.offset < 48 ∧ s = .initial ∧ t = .event 4
    sc := fun _ _ => False }

def matching : MBarrierMatching :=
  { history := fun object => if object = barrierObject then [0,1,5,6] else []
    state := fun object index => if object = barrierObject then lifeAt index else MBarrierLife.initial
    selectedPhase := fun _ => 0 }

theorem initialize_transition :
    (lifeAt 0).apply 0 initRecord.operation = .ok (lifeAt 1) := rfl

theorem arrive_before_copy_transition :
    (lifeAt 1).apply 0 arrival.operation = .ok (lifeAt 2) := rfl

theorem own_complete_tx_transition :
    (lifeAt 2).apply 0 completion.operation = .ok (lifeAt 3) := rfl

theorem successful_wait_transition :
    (lifeAt 3).apply 0 waiting.operation = .ok (lifeAt 4) := rfl

theorem issue_follows_arrive (value : BitVec 8) (rf : RF) :
    (graph value rf).po 1 2 := by
  exact ⟨point 1, point 2, rfl, rfl, rfl, by decide⟩

theorem issue_is_not_before_arrive (value : BitVec 8) (rf : RF) :
    ¬ (graph value rf).po 2 1 := by
  rintro ⟨p, q, hp, hq, hbefore⟩
  have hp' : p = point 2 := Option.some.inj hp.symm
  have hq' : q = point 1 := Option.some.inj hq.symm
  subst p
  subst q
  exact (by unfold ProgramPoint.before; decide : ¬ (point 2).before (point 1)) hbefore

theorem complete_tx_belongs_to_actual_copy (value : BitVec 8) (rf : RF) :
    (graph value rf).bulkCompleteTxOf 2 5 := by
  exact ⟨point 2, issue, barrierAddress, 16, completion, rfl, rfl,
    ⟨point 2, issue, completeEvent, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩

theorem wait_observes_actual_completion (value : BitVec 8) (rf : RF) :
    (graph value rf).observesBulkCompletion matching 2 6 := by
  exact ⟨5, barrierObject, 2, 3, completion, waiting, success,
    ⟨.v0, 0, 0, 1, 0, 16, false, 0⟩,
    complete_tx_belongs_to_actual_copy value rf,
    rfl, rfl, by decide, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩

theorem implicit_release_is_in_wait_scope (value : BitVec 8) (rf : RF) :
    (graph value rf).strong 5 6 := by
  refine ⟨completeEvent, waitEvent, rfl, rfl, ?_⟩
  exact ⟨Or.inr (Or.inr ⟨.cluster, .cta, rfl, rfl, rfl, rfl⟩), rfl⟩

theorem write_has_acquiring_completion_after_prior_arrive (value : BitVec 8) (rf : RF) :
    (graph value rf).bulkAcquiringCompletion matching 4 6 := by
  apply ExecutionGraph.bulk_acquire_from_implicit_release
    (graph value rf) matching 2 4 5 6 waiting
  · exact ⟨point 2, issue, writeEvent, rfl, rfl, rfl⟩
  · exact rfl
  · exact wait_observes_actual_completion value rf
  · exact complete_tx_belongs_to_actual_copy value rf
  · exact implicit_release_is_in_wait_scope value rf
  · exact rfl
  · exact rfl

theorem copy_write_visible_to_later_generic_read (value : BitVec 8) (rf : RF) :
    (graph value rf).bulkCompletionCause matching (graph value rf).po sharedByte 4 7 := by
  refine ⟨6, sharedAddress, sharedAddress,
    write_has_acquiring_completion_after_prior_arrive value rf, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨rfl, writeOperation, destination 7, rfl, Or.inr rfl, rfl, by decide, by decide⟩
  · exact ⟨rfl, readOperation value, destination value, rfl, Or.inl rfl, rfl, (by change 32 ≤ 32; decide), (by change 32 < 48; decide)⟩
  · exact ⟨writeOperation, rfl, rfl⟩
  · exact Or.inl ⟨readOperation value, rfl, rfl⟩
  · exact Or.inl ⟨rfl, point 3, point 4, rfl, rfl, rfl, by decide⟩

theorem implicit_control_has_no_issue_order_shortcut (value : BitVec 8) (rf : RF) :
    ¬ (graph value rf).asyncIssueOrder 2 5 :=
  ExecutionGraph.mbarrier_is_not_async_issue_order (graph value rf) 2 5 completion rfl


theorem control_history_positions (object : PhysicalByte) (index id : Nat)
    (h : ExecutionGraph.mbarrierPosition matching object index id) :
    object = barrierObject ∧
      ((index = 0 ∧ id = 0) ∨ (index = 1 ∧ id = 1) ∨
        (index = 2 ∧ id = 5) ∨ (index = 3 ∧ id = 6)) := by
  by_cases ho : object = barrierObject
  · subst object
    rcases index with _ | (_ | (_ | (_ | index))) <;>
      simp_all [ExecutionGraph.mbarrierPosition, matching]
  · simp [ExecutionGraph.mbarrierPosition, matching, ho] at h

theorem actual_control_records (value : BitVec 8) (rf : RF) (id : Nat) (record : MBarrierRecord)
    (h : (graph value rf).mbarrier? id = some record) :
    (id = 0 ∧ record = initRecord) ∨ (id = 1 ∧ record = arrival) ∨
      (id = 5 ∧ record = completion) ∨ (id = 6 ∧ record = waiting) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))) <;>
    simp_all [ExecutionGraph.mbarrier?, ExecutionGraph.event?, graph,
      issueEvent, sourceEvent, writeEvent, completeEvent, waitEvent, readEvent]

theorem control_protocol_is_satisfied (value : BitVec 8) (rf : RF) :
    (graph value rf).MBarrierProtocol matching := by
  constructor
  · intro object
    by_cases ho : object = barrierObject <;> simp [matching, ho]
  · intro id record h
    rcases actual_control_records value rf id record h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨barrierObject, 0, rfl, rfl⟩
    · exact ⟨barrierObject, 1, rfl, rfl⟩
    · exact ⟨barrierObject, 2, rfl, rfl⟩
    · exact ⟨barrierObject, 3, rfl, rfl⟩
  · intro object index id h
    have hh := control_history_positions object index id h
    clear h
    obtain ⟨rfl, h⟩ := hh
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨initRecord, rfl, rfl, by decide⟩
    · exact ⟨arrival, rfl, rfl, by decide⟩
    · exact ⟨completion, rfl, rfl, by decide⟩
    · exact ⟨waiting, rfl, rfl, by decide⟩
  · intro object
    by_cases ho : object = barrierObject <;> simp [matching, ho, lifeAt]
  · intro object index id record hp hr
    have hh := control_history_positions object index id hp
    clear hp
    obtain ⟨rfl, h⟩ := hh
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have heq : record = initRecord := Option.some.inj hr.symm
      subst record
      exact initialize_transition
    · have heq : record = arrival := Option.some.inj hr.symm
      subst record
      exact arrive_before_copy_transition
    · have heq : record = completion := Option.some.inj hr.symm
      subst record
      exact own_complete_tx_transition
    · have heq : record = waiting := Option.some.inj hr.symm
      subst record
      exact successful_wait_transition
  · intro object i j a b ha hb hpo
    have hhA := control_history_positions object i a ha
    have hhB := control_history_positions object j b hb
    clear ha hb
    obtain ⟨rfl, ha⟩ := hhA
    have hb := hhB.2
    clear hhB
    rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp_all [ExecutionGraph.po, ExecutionGraph.programPoint, ExecutionGraph.event?,
        graph, Event.programPoint, EventOrigin.programPoint, point,
        completeEvent, waitEvent, ProgramPoint.before]
  · intro object index id record wait token hp hr hop ht
    rcases actual_control_records value rf id record hr with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [initRecord, arrival, completion, waiting] at hop
    cases hop
    cases ht
  · intro object index id record count drop tx noComplete token state hp hr hop hs hpositive
    have hh := control_history_positions object index id hp
    clear hp
    obtain ⟨rfl, hh⟩ := hh
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      rcases actual_control_records value rf _ record hr with
        ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      all_goals try simp at h
      all_goals try simp [initRecord, arrival, completion, waiting] at hop
    have heq : state = ⟨.v0, 0, 0, 1, 1, 0, false, 0⟩ :=
      Option.some.inj hs.symm
    subst state
    exact False.elim (Nat.lt_irrefl 0 hpositive)



theorem old_issue_before_release_pattern_does_not_apply (value : BitVec 8) (rf : RF) :
    ¬ (graph value rf).bulkRequestedBeforeRelease matching 2 6 := by
  rintro ⟨complete, object, ci, ai, wi, arrivalId, record, count, drop, tx,
    noComplete, token, state, hc, hci, hai, hwi, hlt, hr, hop, hrelease, hpo, rest⟩
  rcases actual_control_records value rf arrivalId record hr with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · cases hop
  · exact issue_is_not_before_arrive value rf hpo
  · cases hop
  · cases hop

def withWait (value : BitVec 8) (rf : RF) (record : MBarrierRecord) :
    ExecutionGraph (BitVec 8) :=
  { graph value rf with
    events := (graph value rf).events.set 6 ⟨.program (point 3), .mbarrier record⟩ }

theorem relaxed_wait_cannot_publish_data (value : BitVec 8) (rf : RF) :
    ¬ (withWait value rf { waiting with semantics := .relaxed }).bulkAcquiringCompletion
      matching 4 6 := by
  apply ExecutionGraph.relaxed_wait_does_not_publish_bulk
    (withWait value rf { waiting with semantics := .relaxed }) matching 4 6
    { waiting with semantics := .relaxed } rfl rfl

theorem failed_wait_cannot_publish_data (value : BitVec 8) (rf : RF) :
    ¬ (withWait value rf { waiting with operation := .wait { success with success := false } }).bulkAcquiringCompletion matching 4 6 := by
  apply ExecutionGraph.unsuccessful_wait_does_not_publish_bulk
    (withWait value rf { waiting with operation := .wait { success with success := false } })
    matching 4 6 { waiting with operation := .wait { success with success := false } }
    { success with success := false } rfl rfl rfl

theorem completion_visibility_is_in_integrated_causality
    (value : BitVec 8) (rf : RF) (barriers : BarrierMatching) :
    (graph value rf).copyAwareCause barriers matching sharedByte 4 7 := by
  apply ExecutionGraph.bulk_publication_into_copy_aware_cause
  exact ExecutionGraph.bulkCompletionCause_mono (graph value rf) matching
    (fun _ _ h => ExecutionGraph.po_into_copy_aware_base (graph value rf) barriers matching h)
    (copy_write_visible_to_later_generic_read value rf)


def wgmmaRecord : WgmmaIssueRecord ⟨0, by decide⟩ :=
  { pc := 5, format := .f16, destination := fun i => i.val
    aStorage := .shared ⟨0⟩ false, bDescriptor := ⟨0⟩, transposeB := false
    accumulate := false, negateA := false, negateB := false
    a := fun _ => 0, b := fun _ => 0, accumulator := fun _ => 0, result := fun _ => 999 }
def wgmmaAccess : MemoryAccess (BitVec 8) :=
  ⟨⟨.shared cta,32,2,by decide,by decide⟩,fun _ => 7⟩
def wgmmaReadOperation : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread,.load,⟨.weak,none,.async⟩,some wgmmaAccess,none⟩
def wgmmaReadEvent : Event (BitVec 8) :=
  ⟨.asynchronous thread 5 0 8,.memory wgmmaReadOperation⟩
def wgmmaIssue : AsyncIssueRecord := ⟨⟨thread,5,0⟩,.group .wgmma⟩
def graphWithWgmma (value : BitVec 8) (rf : RF) : ExecutionGraph (BitVec 8) :=
  { graph value rf with events := (graph value rf).events ++ [
      ⟨.program (point 5),.wgmmaIssue ⟨0,by decide⟩ wgmmaRecord⟩,
      ⟨.program ⟨thread,5,1,0⟩,.asyncIssue wgmmaIssue⟩,wgmmaReadEvent] }

theorem bulk_operand_copy_completion_is_observed (value : BitVec 8) (rf : RF) :
    (graphWithWgmma value rf).bulkAcquiringCompletion matching 4 6 := by
  let g := graphWithWgmma value rf
  have hc : g.bulkCompleteTxOf 2 5 :=
    ⟨point 2, issue, barrierAddress,16,completion,rfl,rfl,
      ⟨point 2,issue,completeEvent,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  have ho : g.observesBulkCompletion matching 2 6 :=
    ⟨5,barrierObject,2,3,completion,waiting,success,
      ⟨.v0,0,0,1,0,16,false,0⟩,hc,
      rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩
  have hscope : g.strong 5 6 :=
    ⟨completeEvent,waitEvent,rfl,rfl,
      ⟨Or.inr (Or.inr ⟨.cluster,.cta,rfl,rfl,rfl,rfl⟩),rfl⟩⟩
  exact g.bulk_acquire_from_implicit_release matching 2 4 5 6 waiting
    ⟨point 2,issue,writeEvent,rfl,rfl,rfl⟩ rfl ho hc hscope rfl rfl

theorem later_wgmma_has_actual_async_read_identity (value : BitVec 8) (rf : RF) :
    (graphWithWgmma value rf).wgmmaReadOf 8 10 := by
  exact ⟨9,wgmmaReadOperation,
    ⟨point 5,⟨0,by decide⟩,wgmmaRecord,⟨thread,5,1,0⟩,wgmmaIssue,
      rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨⟨thread,5,1,0⟩,wgmmaIssue,wgmmaReadEvent,rfl,rfl,rfl⟩,
    rfl,rfl,rfl⟩

/-- A two-byte WGMMA operand read is ordered after its containing 16-byte
bulk transfer by the actual completed phase. Matrix arithmetic and collective
128-thread admission are deliberately not asserted by this event-path test. -/
theorem completed_bulk_data_reaches_actual_wgmma_operand
    (value : BitVec 8) (rf : RF) (barriers : BarrierMatching) :
    (graphWithWgmma value rf).wgmmaAwareCause barriers matching sharedByte 4 10 := by
  let g := graphWithWgmma value rf
  apply ExecutionGraph.bulk_to_wgmma_into_cause
  refine ⟨6,8,sharedAddress,sharedAddress,
    bulk_operand_copy_completion_is_observed value rf,
    later_wgmma_has_actual_async_read_identity value rf,?_,?_,?_,Or.inl ⟨?_,?_⟩⟩
  · exact ⟨rfl,writeOperation,destination 7,rfl,Or.inr rfl,rfl,by decide,by decide⟩
  · exact ⟨rfl,wgmmaReadOperation,wgmmaAccess,rfl,Or.inl rfl,rfl,by decide,by decide⟩
  · exact ⟨writeOperation,rfl,rfl⟩
  · exact ⟨writeEvent,wgmmaReadEvent,thread,thread,rfl,rfl,rfl,rfl,rfl⟩
  · exact Or.inl ⟨rfl,g.po_into_wgmma_base barriers matching
      ⟨point 3,point 5,rfl,rfl,rfl,by decide⟩⟩


def conditionalSuccess : MBarrierWaitRecord := ⟨.conditional,.parity 0,true,none⟩
def conditionalWaiting : MBarrierRecord :=
  { waiting with operation := .wait conditionalSuccess }
def conditionalGraph (value : BitVec 8) (rf : RF) : ExecutionGraph (BitVec 8) :=
  withWait value rf conditionalWaiting

theorem zero_report_conditional_wait_transition :
    (lifeAt 3).apply 0 conditionalWaiting.operation = .ok (lifeAt 4) := rfl

theorem conditional_wait_observes_the_completed_primary_phase :
    (lifeAt 3).waitObservesPrimary 0 0 conditionalSuccess := by
  exact Or.inr ⟨rfl,rfl,⟨.v0,1,1,1,1,0,false,0⟩,rfl,rfl,rfl⟩

theorem conditional_wait_synchronizes_with_actual_release
    (value : BitVec 8) (rf : RF) :
    (conditionalGraph value rf).mbarrierPhaseSW matching 1 6 := by
  let g := conditionalGraph value rf
  refine ⟨barrierObject,1,3,arrival,conditionalWaiting,conditionalSuccess,
    ⟨.v0,0,0,1,1,0,false,0⟩,
    rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    conditional_wait_observes_the_completed_primary_phase,?_⟩
  exact ⟨⟨.program (point 1),.mbarrier arrival⟩,
    ⟨.program (point 3),.mbarrier conditionalWaiting⟩,rfl,rfl,
    ⟨Or.inl ⟨point 1,point 3,rfl,rfl,rfl,by decide⟩,rfl⟩⟩

theorem conditional_wait_acquires_the_copy_data
    (value : BitVec 8) (rf : RF) :
    (conditionalGraph value rf).bulkAcquiringCompletion matching 4 6 := by
  let g := conditionalGraph value rf
  have hc : g.bulkCompleteTxOf 2 5 :=
    ⟨point 2,issue,barrierAddress,16,completion,rfl,rfl,
      ⟨point 2,issue,completeEvent,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  have ho : g.observesBulkCompletion matching 2 6 :=
    ⟨5,barrierObject,2,3,completion,conditionalWaiting,conditionalSuccess,
      ⟨.v0,0,0,1,0,16,false,0⟩,hc,
      rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,
      conditional_wait_observes_the_completed_primary_phase⟩
  have hs : g.strong 5 6 :=
    ⟨completeEvent,⟨.program (point 3),.mbarrier conditionalWaiting⟩,rfl,rfl,
      ⟨Or.inr (Or.inr ⟨.cluster,.cta,rfl,rfl,rfl,rfl⟩),rfl⟩⟩
  exact g.bulk_acquire_from_implicit_release matching 2 4 5 6 conditionalWaiting
    ⟨point 2,issue,writeEvent,rfl,rfl,rfl⟩ rfl ho hc hs rfl rfl

theorem conditional_release_sync_is_in_computed_base
    (value : BitVec 8) (rf : RF) (barriers : BarrierMatching) :
    (conditionalGraph value rf).copyAwareBaseCausality barriers matching 1 6 :=
  Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inl
    (conditional_wait_synchronizes_with_actual_release value rf)))))

/-- This guard check is about a lifecycle record. Report-on production is a
separate, still unsupported backend; this is not a reachable v1 kernel claim. -/
theorem nonzero_report_cannot_discharge_conditional_completion :
    ¬ ({ lifeAt 3 with reports := fun _ => some (true,1) } :
      MBarrierLife).waitObservesPrimary 0 0 conditionalSuccess := by
  rintro (h | h)
  · cases h.1
  · have hz := h.2.1
    cases hz

theorem conditional_success_does_not_observe_the_next_unfinished_phase :
    ¬ (lifeAt 3).waitObservesPrimary 1 0 conditionalSuccess := by
  rintro (h | h)
  · cases h.1
  · have hz := h.2.1
    cases hz

theorem conditional_control_records (value : BitVec 8) (rf : RF) (id : Nat) (record : MBarrierRecord)
    (h : (conditionalGraph value rf).mbarrier? id = some record) :
    (id = 0 ∧ record = initRecord) ∨ (id = 1 ∧ record = arrival) ∨
      (id = 5 ∧ record = completion) ∨ (id = 6 ∧ record = conditionalWaiting) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))) <;>
    simp_all [ExecutionGraph.mbarrier?, ExecutionGraph.event?, conditionalGraph, withWait, graph,
      issueEvent, sourceEvent, writeEvent, completeEvent, waitEvent, readEvent]

theorem conditional_control_protocol_is_satisfied (value : BitVec 8) (rf : RF) :
    (conditionalGraph value rf).MBarrierProtocol matching := by
  constructor
  · intro object
    by_cases ho : object = barrierObject <;> simp [matching, ho]
  · intro id record h
    rcases conditional_control_records value rf id record h with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨barrierObject, 0, rfl, rfl⟩
    · exact ⟨barrierObject, 1, rfl, rfl⟩
    · exact ⟨barrierObject, 2, rfl, rfl⟩
    · exact ⟨barrierObject, 3, rfl, rfl⟩
  · intro object index id h
    have hh := control_history_positions object index id h
    clear h
    obtain ⟨rfl, h⟩ := hh
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨initRecord, rfl, rfl, by decide⟩
    · exact ⟨arrival, rfl, rfl, by decide⟩
    · exact ⟨completion, rfl, rfl, by decide⟩
    · exact ⟨conditionalWaiting, rfl, rfl, by decide⟩
  · intro object
    by_cases ho : object = barrierObject <;> simp [matching, ho, lifeAt]
  · intro object index id record hp hr
    have hh := control_history_positions object index id hp
    clear hp
    obtain ⟨rfl, h⟩ := hh
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have heq : record = initRecord := Option.some.inj hr.symm
      subst record
      exact initialize_transition
    · have heq : record = arrival := Option.some.inj hr.symm
      subst record
      exact arrive_before_copy_transition
    · have heq : record = completion := Option.some.inj hr.symm
      subst record
      exact own_complete_tx_transition
    · have heq : record = conditionalWaiting := Option.some.inj hr.symm
      subst record
      exact zero_report_conditional_wait_transition
  · intro object i j a b ha hb hpo
    have hhA := control_history_positions object i a ha
    have hhB := control_history_positions object j b hb
    clear ha hb
    obtain ⟨rfl, ha⟩ := hhA
    have hb := hhB.2
    clear hhB
    rcases ha with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      rcases hb with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp_all [ExecutionGraph.po, ExecutionGraph.programPoint, ExecutionGraph.event?,
        conditionalGraph, withWait, graph, Event.programPoint, EventOrigin.programPoint, point,
        completeEvent, waitEvent, ProgramPoint.before]
  · intro object index id record wait token hp hr hop ht
    rcases conditional_control_records value rf id record hr with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [initRecord, arrival, completion, conditionalWaiting] at hop
    cases hop
    cases ht
  · intro object index id record count drop tx noComplete token state hp hr hop hs hpositive
    have hh := control_history_positions object index id hp
    clear hp
    obtain ⟨rfl, hh⟩ := hh
    rcases hh with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    all_goals
      rcases conditional_control_records value rf _ record hr with
        ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      all_goals try simp at h
      all_goals try simp [initRecord, arrival, completion, conditionalWaiting] at hop
    have heq : state = ⟨.v0, 0, 0, 1, 1, 0, false, 0⟩ :=
      Option.some.inj hs.symm
    subst state
    exact False.elim (Nat.lt_irrefl 0 hpositive)




end PTX.Tests.BulkCompletion
