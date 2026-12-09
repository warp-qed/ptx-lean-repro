import Common.PTX.MemoryModel.Protocols.WgmmaProtocol

namespace PTX.Tests.WgmmaOrdering
open PTX.Model

def cta : CTAId := ⟨⟨0,0,0⟩,0⟩
def thread : ThreadId := ⟨cta,0,⟨0, by decide⟩⟩
def point (instruction : Nat) (slot : Nat := 0) : ProgramPoint :=
  ⟨thread, instruction, slot, 0⟩
def n8 : WgmmaN := ⟨0, by decide⟩
def record : WgmmaIssueRecord n8 :=
  { pc := 2, format := .f16, destination := fun i => i.val
    aStorage := .shared ⟨0⟩ false, bDescriptor := ⟨0⟩, transposeB := false
    accumulate := false, negateA := false, negateB := false
    a := fun _ => 0, b := fun _ => 0
    accumulator := fun _ => 0, result := fun _ => 999 }

def access (value : BitVec 8) : MemoryAccess (BitVec 8) :=
  ⟨⟨.shared cta, 0, 2, by decide, by decide⟩, fun _ => value⟩
def writeOperation : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread, .store, ⟨.weak, none, .generic⟩, none, some (access 7)⟩
def readOperation : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread thread, .load, ⟨.weak, none, .async⟩, some (access 7), none⟩
def issue : AsyncIssueRecord := ⟨⟨thread,2,0⟩, .group .wgmma⟩

def proxyKind : EventKind (BitVec 8) := .proxyFence (asyncProxyFence .sharedCTA thread)
def registerKind : EventKind (BitVec 8) := .wgmmaControl ⟨1, .fence⟩
def graph (fence : EventKind (BitVec 8)) (pending : Nat) : ExecutionGraph (BitVec 8) :=
  { events := [
      ⟨.program (point 0), .memory writeOperation⟩,
      ⟨.program (point 1), fence⟩,
      ⟨.program (point 2), .wgmmaIssue n8 record⟩,
      ⟨.program (point 2 1), .asyncIssue issue⟩,
      ⟨.asynchronous thread 2 0 8, .memory readOperation⟩,
      ⟨.program (point 3), .asyncCommit .wgmma⟩,
      ⟨.program (point 4), .asyncWait ⟨.wgmma, pending, .full⟩⟩,
      ⟨.program (point 5), .memory writeOperation⟩]
    layout := fun address =>
      if address.space = .shared cta then some ⟨0, address.offset.toNat⟩ else none
    initial := fun _ => 0
    rf := fun _ _ _ => False
    co := fun _ _ _ => False
    sc := fun _ _ => False }

theorem actual_shared_read_belongs_to_wgmma (fence : EventKind (BitVec 8)) (pending : Nat) :
    (graph fence pending).wgmmaReadOf 2 4 := by
  exact ⟨3, readOperation,
    ⟨point 2, n8, record, point 2 1, issue, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨point 2 1, issue, ⟨.asynchronous thread 2 0 8, .memory readOperation⟩,
      rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

theorem async_proxy_fence_orders_actual_wgmma_input :
    (graph proxyKind 0).wgmmaProxyFenceOrder 1 4 := by
  refine ⟨2, ⟨.program (point 1), proxyKind⟩, asyncProxyFence .sharedCTA thread,
    readOperation, access 7, actual_shared_read_belongs_to_wgmma proxyKind 0,
    rfl, rfl, rfl, Or.inl ⟨rfl,rfl⟩, ?_, rfl, rfl, ?_⟩
  · exact ⟨point 1, point 2, rfl, rfl, rfl, by decide⟩
  · intro i
    exact ⟨rfl, True.intro⟩

theorem register_fence_cannot_order_wgmma_memory :
    ¬ (graph registerKind 0).wgmmaProxyFenceOrder 1 4 :=
  ExecutionGraph.wgmma_control_is_not_memory_proxy_fence
    (graph registerKind 0) 1 4 (point 1) ⟨1, .fence⟩ rfl

theorem event_list_position_does_not_supply_wgmma_issue_order :
    ¬ (graph proxyKind 0).asyncIssueOrder 3 4 :=
  ExecutionGraph.wgmma_has_no_automatic_issue_order
    (graph proxyKind 0) 3 4 (point 2 1) issue rfl rfl

theorem generic_store_reaches_wgmma_read_through_actual_proxy_fence
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    (graph proxyKind 0).wgmmaAwareCause barriers mbarriers ⟨0,0⟩ 0 4 := by
  let g := graph proxyKind 0
  have hwrite : g.accessesAddress 0 ⟨.shared cta, 0⟩ ⟨0,0⟩ :=
    ⟨rfl, writeOperation, access 7, rfl, Or.inr rfl, rfl, by decide, by decide⟩
  have hread : g.accessesAddress 4 ⟨.shared cta, 0⟩ ⟨0,0⟩ :=
    ⟨rfl, readOperation, access 7, rfl, Or.inl rfl, rfl, by decide, by decide⟩
  apply ExecutionGraph.generic_write_to_wgmma_from_proxy_fence
    g barriers mbarriers ⟨0,0⟩ 0 1 4 ⟨.shared cta,0⟩ ⟨.shared cta,0⟩
    hwrite hread ⟨writeOperation, rfl, rfl⟩ ⟨readOperation,rfl,rfl⟩
  · refine ⟨⟨.program (point 1),proxyKind⟩, asyncProxyFence .sharedCTA thread,
      ⟨.asynchronous thread 2 0 8,.memory readOperation⟩, rfl,rfl,rfl,
      rfl, Or.inl ⟨rfl,rfl⟩,
      ⟨⟨.program (point 1),proxyKind⟩,
        ⟨.asynchronous thread 2 0 8,.memory readOperation⟩,
        thread,thread,rfl,rfl,rfl,rfl,rfl⟩, ?_, ?_⟩
    · exact ⟨⟨.shared cta,0⟩, hread, rfl, True.intro⟩
    · exact g.wgmma_proxy_fence_into_base barriers mbarriers
        async_proxy_fence_orders_actual_wgmma_input
  · exact Or.inl ⟨rfl, g.po_into_wgmma_base barriers mbarriers
      ⟨point 0, point 1, rfl,rfl,rfl,by decide⟩⟩

/- These are event-path regressions, not an admitted 128-thread WGMMA kernel:
full collective participation and the complete memory laws are not asserted. -/

theorem only_one_commit (pending id : Nat)
    (h : (graph proxyKind pending).isCommit id .wgmma) : id = 5 := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))) <;>
    simp_all [ExecutionGraph.isCommit, ExecutionGraph.event?, graph, proxyKind]

theorem actual_commit_is_first (pending : Nat) :
    (graph proxyKind pending).firstCommit .wgmma 3 5 := by
  refine ⟨⟨⟨.program (point 3),.asyncCommit .wgmma⟩,point 3,rfl,rfl,rfl⟩,
    ⟨point 2 1,point 3,rfl,rfl,rfl,by decide⟩, ?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  have hm := only_one_commit pending middle hcommit
  subst middle
  exact (graph proxyKind pending).po_irreflexive 5 hafter

theorem actual_group_ranks (pending : Nat) :
    (graph proxyKind pending).commitsBefore .wgmma 5 = 0 ∧
      (graph proxyKind pending).commitsBefore .wgmma 6 = 1 := by
  classical
  constructor <;>
    norm_num [ExecutionGraph.commitsBefore, ExecutionGraph.isCommit,
      ExecutionGraph.po, ExecutionGraph.programPoint, ExecutionGraph.event?,
      graph, proxyKind, Event.programPoint, EventOrigin.programPoint,
      point, ProgramPoint.before, List.range_succ]

theorem wait_zero_completes_the_committed_group :
    (graph proxyKind 0).requiredGroup 3 6 := by
  refine ⟨point 2 1,issue,point 4,⟨.wgmma,0,.full⟩,5,
    rfl,rfl,rfl,actual_commit_is_first 0,
    ⟨point 3,point 4,rfl,rfl,rfl,by decide⟩, ?_⟩
  rw [(actual_group_ranks 0).1, (actual_group_ranks 0).2]
  decide

theorem wait_one_may_leave_this_group_pending :
    ¬ (graph proxyKind 1).requiredGroup 3 6 := by
  rintro ⟨p,r,wp,wr,commit,hi,hw,hfamily,hfirst,hpo,hcount⟩
  have heq : (p,r) = (point 2 1,issue) := Option.some.inj hi.symm
  have hweq : (wp,wr) = (point 4,⟨.wgmma,1,.full⟩) := Option.some.inj hw.symm
  cases heq
  cases hweq
  have hc := only_one_commit 1 commit hfirst.1
  subst commit
  rw [(actual_group_ranks 1).1, (actual_group_ranks 1).2] at hcount
  norm_num at hcount

theorem actual_input_read_completes_at_wait_zero :
    (graph proxyKind 0).groupCompletionOrder 4 6 := by
  exact ⟨3, point 4, ⟨.wgmma,0,.full⟩, readOperation,
    wait_zero_completes_the_committed_group,
    ⟨point 2 1,issue,⟨.asynchronous thread 2 0 8,.memory readOperation⟩,rfl,rfl,rfl⟩,
    rfl,rfl,Or.inl rfl⟩

theorem completed_wgmma_orders_subsequent_generic_buffer_reuse
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    (graph proxyKind 0).wgmmaAwareCause barriers mbarriers ⟨0,0⟩ 4 7 := by
  let g := graph proxyKind 0
  apply ExecutionGraph.wgmma_completion_into_cause
  refine ⟨2,6,point 4,⟨.wgmma,0,.full⟩,⟨.shared cta,0⟩,⟨.shared cta,0⟩,
    actual_shared_read_belongs_to_wgmma proxyKind 0,rfl,rfl,rfl,
    actual_input_read_completes_at_wait_zero,?_,?_,?_,?_⟩
  · exact ⟨rfl,readOperation,access 7,rfl,Or.inl rfl,rfl,by decide,by decide⟩
  · exact ⟨rfl,writeOperation,access 7,rfl,Or.inr rfl,rfl,by decide,by decide⟩
  · exact ⟨writeOperation,rfl,rfl⟩
  · exact Or.inl ⟨rfl,g.po_into_wgmma_base barriers mbarriers
      ⟨point 4,point 5,rfl,rfl,rfl,by decide⟩⟩

end PTX.Tests.WgmmaOrdering
