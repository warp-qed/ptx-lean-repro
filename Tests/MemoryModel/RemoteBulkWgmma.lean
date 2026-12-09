import Common.PTX.MemoryModel.ComponentConsistency

namespace PTX.Tests.RemoteBulkWgmma
open PTX.Model
noncomputable section

structure Config where
  fenceEnabled : Bool := true
  waitScope : Scope := .cluster

def producerCTA : CTAId := ⟨⟨0,0,0⟩,0⟩
def consumerCTA : CTAId := ⟨⟨0,0,0⟩,1⟩
def producer : ThreadId := ⟨producerCTA,0,⟨0,by decide⟩⟩
def consumer : ThreadId := ⟨consumerCTA,0,⟨0,by decide⟩⟩
def point (t : ThreadId) (i : Nat) : ProgramPoint := ⟨t,i,0,0⟩
def address : ByteAddress := ⟨.shared consumerCTA,32⟩
def barrierObject : PhysicalByte := ⟨2,0⟩
def byte : PhysicalByte := ⟨2,32⟩
def barrierAddress : ByteAddress := ⟨.shared consumerCTA,0⟩
def initRecord : MBarrierRecord := ⟨barrierAddress,.relaxed,.cta,.initialize .v0 1⟩
def arrival : MBarrierRecord :=
  ⟨barrierAddress,.release,.cluster,.update (.arrive 1 false 16 false) none⟩
def completion : MBarrierRecord :=
  ⟨barrierAddress,.release,.cluster,.update (.completeTx 16) none⟩
def success : MBarrierWaitRecord := ⟨.primary,.parity 0,true,none⟩
def waiting (c : Config) : MBarrierRecord := ⟨barrierAddress,.acquire,c.waitScope,.wait success⟩

def life : Nat → MBarrierLife
  | 0 => MBarrierLife.initial
  | 1 => ⟨0,some ⟨.v0,0,0,1,1,0,false,0⟩,fun _ => none⟩
  | 2 => ⟨0,some ⟨.v0,0,0,1,0,16,false,0⟩,fun _ => none⟩
  | _ => ⟨0,some ⟨.v0,1,1,1,1,0,false,0⟩,put (fun _ => none) 0 (some (false,0))⟩

def matching : MBarrierMatching :=
  ⟨fun b => if b = barrierObject then [0,1,5,6] else [],
    fun b i => if b = barrierObject then life i else MBarrierLife.initial,fun _ => 0⟩

def payload (i : Fin 16) : SymbolicByte :=
  realBytes .f16 7 ⟨i.val % 2,Nat.mod_lt _ (by decide)⟩
def sourceAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared producerCTA,32,16,by decide,by decide⟩,payload⟩
def destinationAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared consumerCTA,32,16,by decide,by decide⟩,payload⟩
def sourceRead : MemoryOperation SymbolicByte :=
  ⟨.gpuThread producer,.load,⟨.weak,none,.async⟩,some sourceAccess,none⟩
def dataWrite : MemoryOperation SymbolicByte :=
  ⟨.gpuThread producer,.store,⟨.weak,none,.async⟩,none,some destinationAccess⟩
def copyIssue : AsyncIssueRecord := ⟨⟨producer,1,0⟩,.mbarrier barrierAddress 16⟩
def completionEvent : Event SymbolicByte :=
  ⟨.asynchronous producer 1 0 2,.mbarrier completion⟩
def writeEvent : Event SymbolicByte :=
  ⟨.asynchronous producer 1 0 1,.memory dataWrite⟩

def descriptor : WgmmaDescriptor :=
  WgmmaDescriptor.encode ⟨2#14,1#14,1#14,0#3,0#2⟩
def record : WgmmaIssueRecord ⟨0,by decide⟩ :=
  { pc := 4,format := .f16,destination := fun i => i.val
    aStorage := .shared descriptor false,bDescriptor := descriptor,transposeB := false
    accumulate := false,negateA := false,negateB := false
    a := fun _ => 0,b := fun _ => 7,accumulator := fun _ => 0,result := fun _ => 999 }
def inputAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared consumerCTA,32,2,by decide,by decide⟩,realBytes .f16 7⟩
def inputRead : MemoryOperation SymbolicByte :=
  ⟨.gpuThread consumer,.load,⟨.weak,none,.async⟩,some inputAccess,none⟩
def inputEvent : Event SymbolicByte :=
  ⟨.asynchronous consumer 4 0 8,.memory inputRead⟩
def matrixIssue : AsyncIssueRecord := ⟨⟨consumer,4,0⟩,.group .wgmma⟩
def fence : ProxyFence := ⟨.generic,.async,.bidirectional,none,.sharedCTA consumerCTA,none⟩
def fenceEvent (c : Config) : Event SymbolicByte :=
  ⟨.program (point consumer 3),if c.fenceEnabled then .proxyFence fence else .aliasFence⟩

def graph (c : Config) : ExecutionGraph SymbolicByte :=
  { events := [
      ⟨.program (point consumer 0),.mbarrier initRecord⟩,
      ⟨.program (point consumer 1),.mbarrier arrival⟩,
      ⟨.program (point producer 1),.asyncIssue copyIssue⟩,
      ⟨.asynchronous producer 1 0 0,.memory sourceRead⟩,
      writeEvent,completionEvent,
      ⟨.program (point consumer 2),.mbarrier (waiting c)⟩,fenceEvent c,
      ⟨.program (point consumer 4),.wgmmaIssue ⟨0,by decide⟩ record⟩,
      ⟨.program ⟨consumer,4,1,0⟩,.asyncIssue matrixIssue⟩,inputEvent]
    layout := fun a => match a.space with
      | .shared owner => some ⟨owner.block+1,a.offset.toNat⟩
      | _ => none
    initial := fun b => realBytes .f16 7 ⟨b.offset % 2,Nat.mod_lt _ (by decide)⟩
    rf := fun _ _ _ => False
    co := fun _ _ _ => False
    sc := fun _ _ => False }

theorem initialize_transition :
    (life 0).apply 0 initRecord.operation = .ok (life 1) := rfl
theorem arrive_transition :
    (life 1).apply 0 arrival.operation = .ok (life 2) := rfl
theorem complete_transition :
    (life 2).apply 0 completion.operation = .ok (life 3) := rfl
theorem wait_transition :
    (life 3).apply 0 (waiting {}).operation = .ok (life 4) := rfl

theorem completed_copy (c : Config) : (graph c).bulkCompleteTxOf 2 5 :=
  ⟨point producer 1,copyIssue,barrierAddress,16,completion,rfl,rfl,
    ⟨point producer 1,copyIssue,completionEvent,rfl,rfl,rfl⟩,
    rfl,rfl,rfl,rfl,rfl⟩

theorem observed_completed_copy (c : Config) :
    (graph c).observesBulkCompletion matching 2 6 :=
  ⟨5,barrierObject,2,3,completion,waiting c,success,⟨.v0,0,0,1,0,16,false,0⟩,
    completed_copy c,rfl,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem acquiring_cluster_completion :
    (graph {}).bulkAcquiringCompletion matching 4 6 := by
  apply ExecutionGraph.bulk_acquire_from_implicit_release (graph {}) matching 2 4 5 6 (waiting {})
  · exact ⟨point producer 1,copyIssue,writeEvent,rfl,rfl,rfl⟩
  · rfl
  · exact observed_completed_copy {}
  · exact completed_copy {}
  · exact ⟨completionEvent,⟨.program (point consumer 2),.mbarrier (waiting {})⟩,rfl,rfl,
      ⟨Or.inr (Or.inr ⟨.cluster,.cluster,rfl,rfl,rfl,rfl⟩),rfl⟩⟩
  · rfl
  · rfl

theorem actual_matrix_input (c : Config) : (graph c).wgmmaReadOf 8 10 :=
  ⟨9,inputRead,⟨point consumer 4,⟨0,by decide⟩,record,⟨consumer,4,1,0⟩,matrixIssue,
    rfl,rfl,rfl,rfl,rfl,rfl⟩,
    ⟨⟨consumer,4,1,0⟩,matrixIssue,inputEvent,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

theorem copy_and_matrix_have_different_issuing_ctas (c : Config) :
    ¬ (graph c).sameCTA 4 10 := by
  simp [ExecutionGraph.sameCTA,ExecutionGraph.event?,graph,writeEvent,inputEvent,
    EventOrigin.participant,producer,consumer,producerCTA,consumerCTA]

theorem explicit_fence_orders_actual_matrix_input :
    (graph {}).wgmmaProxyFenceOrder 7 10 := by
  refine ⟨8,fenceEvent {},fence,inputRead,inputAccess,
    actual_matrix_input {},rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩,
    ⟨point consumer 3,point consumer 4,rfl,rfl,rfl,by decide⟩,rfl,rfl,?_⟩
  intro i
  exact ⟨rfl,True.intro⟩

theorem cross_cta_copy_reaches_matrix_via_explicit_fence (barriers : BarrierMatching) :
    (graph {}).wgmmaAwareCause barriers matching byte 4 10 := by
  let g := graph {}
  apply ExecutionGraph.bulk_to_wgmma_into_cause
  refine ⟨6,8,address,address,acquiring_cluster_completion,actual_matrix_input {},?_,?_,
    ⟨dataWrite,rfl,rfl⟩,Or.inr ⟨7,?_,?_⟩⟩
  · exact ⟨rfl,dataWrite,destinationAccess,rfl,Or.inr rfl,rfl,by decide,by decide⟩
  · exact ⟨rfl,inputRead,inputAccess,rfl,Or.inl rfl,rfl,by decide,by decide⟩
  · exact Or.inl ⟨rfl,g.po_into_wgmma_base barriers matching
      ⟨point consumer 2,point consumer 3,rfl,rfl,rfl,by decide⟩⟩
  · refine ⟨fenceEvent {},fence,inputEvent,rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩,?_,?_,?_⟩
    · exact ⟨fenceEvent {},inputEvent,consumer,consumer,rfl,rfl,rfl,rfl,rfl⟩
    · exact ⟨address,⟨rfl,inputRead,inputAccess,rfl,Or.inl rfl,rfl,by decide,by decide⟩,
        rfl,True.intro⟩
    · exact g.wgmma_proxy_fence_into_base barriers matching explicit_fence_orders_actual_matrix_input

theorem no_fence_event_when_disabled (id : Nat) (event : Event SymbolicByte)
    (f : ProxyFence) (he : (graph { fenceEnabled := false }).event? id = some event)
    (hk : event.kind = .proxyFence f) : False := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))))) <;>
    simp_all [ExecutionGraph.event?,graph,fenceEvent,writeEvent,completionEvent,inputEvent] <;>
    (subst event; cases hk)

theorem missing_fence_rejects_cross_cta_publication (base : Rel Nat) :
    ¬ (graph { fenceEnabled := false }).bulkToWgmmaCause matching base byte 4 10 := by
  intro h
  obtain ⟨waitId,operation,f,ax,ay,_,_,_,hbridge⟩ :=
    ExecutionGraph.bulk_to_wgmma_cross_cta_needs_proxy_fence _ matching base byte 4 10 h
      (copy_and_matrix_have_different_issuing_ctas _)
  obtain ⟨event,pf,_,he,hk,_⟩ := hbridge
  exact no_fence_event_when_disabled f event pf he hk

/- This is a partial event-path fixture, not a full 128-thread WGMMA source
execution, matrix-result proof or full-Consistent admission witness. -/

theorem descriptor_points_to_the_tested_input :
    wgmmaOperandByteAddress descriptor .b16 .k 0 0 = 32#64 := by decide

theorem copied_payload_matches_matrix_input (i : Fin 2) :
    destinationAccess.payload ⟨i.val,by have h := i.isLt; change i.val < 16; omega⟩ =
      inputAccess.payload i := by
  change realBytes .f16 7 ⟨i.val % 2,Nat.mod_lt _ (by decide)⟩ = realBytes .f16 7 i
  congr 1
  apply Fin.ext
  exact Nat.mod_eq_of_lt i.isLt

theorem actual_complete_tx_id (c : Config) (issue complete : Nat)
    (h : (graph c).bulkCompleteTxOf issue complete) : complete = 5 := by
  obtain ⟨_,_,_,_,control,_,_,_,hm,_,hop,_⟩ := h
  cases hf : c.fenceEnabled <;>
    rcases complete with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | complete)))))))))) <;>
    simp_all [ExecutionGraph.mbarrier?,ExecutionGraph.event?,graph,completionEvent,
      writeEvent,inputEvent,fenceEvent,initRecord,arrival,completion,waiting] <;>
    (subst control; cases hop)

theorem cta_wait_scope_cannot_acquire_remote_completion :
    ¬ (graph { waitScope := .cta }).strong 5 6 := by
  simp [ExecutionGraph.strong,ExecutionGraph.event?,graph,completionEvent,
    Event.morallyStrong,Event.memory?,Event.scope?,Event.proxy,
    ExecutionGraph.po,ExecutionGraph.programPoint,Event.programPoint,EventOrigin.programPoint,
    point,Scope.includesParticipant,Scope.includes,EventOrigin.participant,
    completion,waiting,producer,consumer,producerCTA,consumerCTA]

theorem cta_wait_scope_cannot_publish_remote_copy :
    ¬ (graph { waitScope := .cta }).bulkAcquiringCompletion matching 4 6 := by
  intro h
  obtain ⟨issue,complete,_,hc,hs⟩ :=
    ExecutionGraph.bulk_acquiring_completion_has_scoped_release _ matching 4 6 h
  obtain rfl := actual_complete_tx_id { waitScope := .cta } issue complete hc
  exact cta_wait_scope_cannot_acquire_remote_completion hs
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

theorem actual_control_records  (id : Nat) (record : MBarrierRecord)
    (h : (graph {}).mbarrier? id = some record) :
    (id = 0 ∧ record = initRecord) ∨ (id = 1 ∧ record = arrival) ∨
      (id = 5 ∧ record = completion) ∨ (id = 6 ∧ record = (waiting {})) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))))))) <;>
    simp_all [ExecutionGraph.mbarrier?, ExecutionGraph.event?, graph,
      writeEvent, completionEvent, fenceEvent, inputEvent]

theorem control_protocol_is_satisfied  :
    (graph {}).MBarrierProtocol matching := by
  constructor
  · intro object
    by_cases ho : object = barrierObject <;> simp [matching, ho]
  · intro id record h
    rcases actual_control_records id record h with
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
    · exact ⟨(waiting {}), rfl, rfl, by decide⟩
  · intro object
    by_cases ho : object = barrierObject <;> simp [matching, ho, life]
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
      exact arrive_transition
    · have heq : record = completion := Option.some.inj hr.symm
      subst record
      exact complete_transition
    · have heq : record = (waiting {}) := Option.some.inj hr.symm
      subst record
      exact wait_transition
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
        completionEvent, waiting, producer, consumer, producerCTA, consumerCTA, ProgramPoint.before]
  · intro object index id record wait token hp hr hop ht
    rcases actual_control_records id record hr with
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
      rcases actual_control_records _ record hr with
        ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
      all_goals try simp at h
      all_goals try simp [initRecord, arrival, completion, waiting] at hop
    have heq : state = ⟨.v0, 0, 0, 1, 1, 0, false, 0⟩ :=
      Option.some.inj hs.symm
    subst state
    exact False.elim (Nat.lt_irrefl 0 hpositive)




end
end PTX.Tests.RemoteBulkWgmma
