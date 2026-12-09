import Common.Proof


namespace PTX.Tests.TmaDescriptorCompletion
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

def descriptorAccess : MemoryAccess (BitVec 8) :=
  ⟨⟨.global 0,0,128,by decide,by decide⟩,fun _ => 7⟩
def descriptorOperation : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread,.load,⟨.weak,none,.tensormap⟩,some descriptorAccess,none⟩
def descriptorIssue : AsyncIssueRecord := ⟨⟨thread,2,1⟩,.group .bulkCopy⟩
def descriptorIssueEvent : Event (BitVec 8) :=
  ⟨.program ⟨thread,2,1,0⟩,.asyncIssue descriptorIssue⟩
def descriptorEvent : Event (BitVec 8) :=
  ⟨.asynchronous thread 2 1 0,.memory descriptorOperation⟩
def descriptorReuse : MemoryAccess (BitVec 8) :=
  ⟨⟨.global 0,0,1,by decide,by decide⟩,fun _ => 9⟩
def reuseOperation : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some descriptorReuse⟩
def reuseEvent : Event (BitVec 8) :=
  ⟨.program (point 5),.memory reuseOperation⟩

def graph (value : BitVec 8) (rf : RF) : ExecutionGraph (BitVec 8) :=
  { events := [⟨.program (point 0), .mbarrier initRecord⟩,
      ⟨.program (point 1), .mbarrier arrival⟩, issueEvent,
      sourceEvent, writeEvent, completeEvent, waitEvent, readEvent value,descriptorIssueEvent,descriptorEvent,reuseEvent]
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
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))))) <;>
    simp_all [ExecutionGraph.mbarrier?, ExecutionGraph.event?, graph,
      issueEvent, sourceEvent, writeEvent, completeEvent, waitEvent, readEvent,
      descriptorIssueEvent,descriptorEvent,reuseEvent]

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



/-- A partial event/control fixture. No full TMA element inventory, rf/co
witness, parsed-source execution or whole-kernel admission is asserted. -/
theorem descriptor_is_paired_with_actual_data_issue (value : BitVec 8) (rf : RF) :
    (graph value rf).tmaDescriptorReadOf 2 9 := by
  refine ⟨point 2,issue,barrierAddress,16,8,⟨thread,2,1,0⟩,descriptorIssue,
    descriptorOperation,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨⟨thread,2,1,0⟩,descriptorIssue,descriptorEvent,rfl,rfl,rfl⟩

theorem descriptor_completion_uses_actual_mbarrier_phase (value : BitVec 8) (rf : RF) :
    (graph value rf).tmaDescriptorAcquiringCompletion matching 9 6 := by
  refine ⟨2,waiting,descriptor_is_paired_with_actual_data_issue value rf,
    wait_observes_actual_completion value rf,?_,rfl,rfl⟩
  exact ⟨5,complete_tx_belongs_to_actual_copy value rf,
    implicit_release_is_in_wait_scope value rf⟩

theorem mbarrier_completion_permits_descriptor_storage_reuse (value : BitVec 8) (rf : RF) :
    (graph value rf).tmaDescriptorCompletionCause matching (graph value rf).po ⟨0,0⟩ 9 10 := by
  refine ⟨6,⟨.global 0,0⟩,⟨.global 0,0⟩,
    descriptor_completion_uses_actual_mbarrier_phase value rf,?_,?_,?_,?_⟩
  · exact ⟨rfl,descriptorOperation,descriptorAccess,rfl,Or.inl rfl,rfl,by decide,by decide⟩
  · exact ⟨rfl,reuseOperation,descriptorReuse,rfl,Or.inr rfl,rfl,by decide,by decide⟩
  · exact ⟨reuseOperation,rfl,rfl⟩
  · exact Or.inl ⟨rfl,point 3,point 5,rfl,rfl,rfl,by decide⟩

theorem descriptor_reuse_in_copy_causality (value : BitVec 8) (rf : RF)
    (barriers : BarrierMatching) :
    (graph value rf).copyAwareCause barriers matching ⟨0,0⟩ 9 10 := by
  apply ExecutionGraph.tma_descriptor_into_copy_aware_cause
  exact ExecutionGraph.tmaDescriptorCompletionCause_mono _ matching
    (fun _ _ h => ExecutionGraph.po_into_copy_aware_base _ barriers matching h)
    (mbarrier_completion_permits_descriptor_storage_reuse value rf)

theorem descriptor_reuse_in_wgmma_causality (value : BitVec 8) (rf : RF)
    (barriers : BarrierMatching) :
    (graph value rf).wgmmaAwareCause barriers matching ⟨0,0⟩ 9 10 := by
  apply ExecutionGraph.tma_descriptor_into_wgmma_cause
  exact ExecutionGraph.tmaDescriptorCompletionCause_mono _ matching
    (fun _ _ h => ExecutionGraph.po_into_wgmma_base _ barriers matching h)
    (mbarrier_completion_permits_descriptor_storage_reuse value rf)

def withWait (value : BitVec 8) (rf : RF) (record : MBarrierRecord) : ExecutionGraph (BitVec 8) :=
  {graph value rf with events := (graph value rf).events.set 6 ⟨.program (point 3),.mbarrier record⟩}

theorem relaxed_wait_does_not_complete_descriptor_for_reuse (value : BitVec 8) (rf : RF) :
    ¬ (withWait value rf {waiting with semantics := .relaxed}).tmaDescriptorAcquiringCompletion
      matching 9 6 := by
  intro h
  obtain ⟨record,hr,ha⟩ := ExecutionGraph.tma_descriptor_completion_requires_acquire _ matching 9 6 h
  have he : record = {waiting with semantics := .relaxed} := Option.some.inj hr.symm
  subst record
  cases ha

theorem descriptor_completion_does_not_refresh_tensormap (value : BitVec 8) (rf : RF)
    (base : Rel Nat) :
    ¬ (graph value rf).tmaDescriptorCompletionCause matching base ⟨0,0⟩ 10 9 :=
  ExecutionGraph.tma_descriptor_completion_does_not_refresh _ matching base ⟨0,0⟩ 10 9
    ⟨descriptorOperation,rfl,rfl⟩

theorem data_complete_tx_stays_outside_po (value : BitVec 8) (rf : RF) :
    ¬ (graph value rf).asyncIssueOrder 2 5 :=
  ExecutionGraph.mbarrier_is_not_async_issue_order _ 2 5 completion rfl


theorem failed_wait_cannot_publish_descriptor (value : BitVec 8) (rf : RF) :
    ¬ (withWait value rf {waiting with operation := .wait {success with success := false}}).tmaDescriptorAcquiringCompletion matching 9 6 :=
  ExecutionGraph.tma_descriptor_failed_wait_cannot_publish _ matching 9 6
    {waiting with operation := .wait {success with success := false}}
    {success with success := false} rfl rfl rfl

def withGroupWait (value : BitVec 8) (rf : RF) : ExecutionGraph (BitVec 8) :=
  {graph value rf with events := (graph value rf).events.set 6 ⟨.program (point 3),.asyncWait ⟨.bulkCopy,0,.read⟩⟩}

theorem group_read_wait_is_not_data_mbarrier_completion (value : BitVec 8) (rf : RF) :
    ¬ (withGroupWait value rf).tmaDescriptorAcquiringCompletion matching 9 6 :=
  ExecutionGraph.tma_descriptor_group_wait_not_mbarrier_completion _ matching 9 6 rfl

end PTX.Tests.TmaDescriptorCompletion
