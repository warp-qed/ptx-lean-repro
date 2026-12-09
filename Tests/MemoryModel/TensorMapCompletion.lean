import Common.PTX.Observation.Completion

namespace PTX.Tests.TensorMapCompletion
open PTX.Model

def cta : CTAId := ⟨⟨0,0,0⟩,0⟩
def thread : ThreadId := ⟨cta,0,⟨0,by decide⟩⟩
def descriptorPoint : ProgramPoint := ⟨thread,0,0,0⟩
def dataPoint : ProgramPoint := ⟨thread,0,1,0⟩
def barrier : ByteAddress := ⟨.shared cta,0⟩
def map : TensorMap2D := ⟨.u8,256,16,1,16,16,1,1,.none⟩
def descriptorAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,0,128,by decide,by decide⟩,fun i => .tensorMapFragment map i⟩
def dataAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.shared cta,32,16,by decide,by decide⟩,fun _ => .bits 0⟩
def reuseAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,0,1,by decide,by decide⟩,fun _ => .bits 0⟩
def descriptorOperation : MemoryOperation SymbolicByte :=
  ⟨.gpuThread thread,.load,⟨.weak,none,.tensormap⟩,some descriptorAccess,none⟩
def dataOperation : MemoryOperation SymbolicByte :=
  ⟨.gpuThread thread,.store,⟨.weak,none,.async⟩,none,some dataAccess⟩
def reuseOperation : MemoryOperation SymbolicByte :=
  ⟨.gpuThread thread,.store,⟨.weak,none,.generic⟩,none,some reuseAccess⟩
def descriptorIssue : AsyncIssueRecord := ⟨⟨thread,0,1⟩,.group .bulkCopy⟩
def dataIssue : AsyncIssueRecord := ⟨⟨thread,0,0⟩,.mbarrier barrier 16⟩
def descriptorEvent : Event SymbolicByte :=
  ⟨.asynchronous thread 0 1 0,.memory descriptorOperation⟩
def dataEvent : Event SymbolicByte :=
  ⟨.asynchronous thread 0 0 2,.memory dataOperation⟩
def graph (kind : AsyncCompletionKind) : ExecutionGraph SymbolicByte :=
  { events := [
      ⟨.program descriptorPoint,.asyncIssue descriptorIssue⟩,
      ⟨.program dataPoint,.asyncIssue dataIssue⟩,
      descriptorEvent,dataEvent,
      ⟨.program ⟨thread,1,0,0⟩,.asyncCommit .bulkCopy⟩,
      ⟨.program ⟨thread,2,0,0⟩,.asyncWait ⟨.bulkCopy,0,kind⟩⟩,
      ⟨.program ⟨thread,3,0,0⟩,.memory reuseOperation⟩]
    layout := fun address => match address.space with
      | .global 0 => some ⟨0,address.offset.toNat⟩
      | .shared _ => some ⟨1,address.offset.toNat⟩
      | _ => none
    initial := fun _ => .bits 0
    rf := fun _ _ _ => False
    co := fun _ _ _ => False
    sc := fun _ _ => False }

theorem actual_async_issues (kind : AsyncCompletionKind) (id : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord)
    (h : (graph kind).asyncIssue? id = some (point,record)) :
    (id = 0 ∧ point = descriptorPoint ∧ record = descriptorIssue) ∨
      (id = 1 ∧ point = dataPoint ∧ record = dataIssue) := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))) <;>
    simp_all [ExecutionGraph.asyncIssue?,ExecutionGraph.event?,graph,descriptorEvent,dataEvent]

theorem issue_identities_are_valid (kind : AsyncCompletionKind) :
    (graph kind).AsyncIdentityRules := by
  constructor
  · intro id point record h
    rcases actual_async_issues kind id point record h with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
  · intro a b p q ra rb ha hb hid
    rcases actual_async_issues kind a p ra ha with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rcases actual_async_issues kind b q rb hb with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp_all [descriptorIssue,dataIssue]
  · intro id event identity he hi
    rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))
    all_goals simp [ExecutionGraph.event?,graph] at he
    all_goals subst event
    · simp [EventOrigin.asyncIdentity?] at hi
    · simp [EventOrigin.asyncIdentity?] at hi
    · exact ⟨0,descriptorPoint,descriptorIssue,descriptorEvent,rfl,rfl,rfl⟩
    · exact ⟨1,dataPoint,dataIssue,dataEvent,rfl,rfl,rfl⟩
    · simp [EventOrigin.asyncIdentity?] at hi
    · simp [EventOrigin.asyncIdentity?] at hi
    · simp [EventOrigin.asyncIdentity?] at hi

theorem only_bulk_commit (kind : AsyncCompletionKind) (id : Nat)
    (h : (graph kind).isCommit id .bulkCopy) : id = 4 := by
  rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | id)))))) <;>
    simp_all [ExecutionGraph.isCommit,ExecutionGraph.event?,graph,descriptorEvent,dataEvent]

theorem descriptor_first_commit (kind : AsyncCompletionKind) :
    (graph kind).firstCommit .bulkCopy 0 4 := by
  refine ⟨⟨⟨.program ⟨thread,1,0,0⟩,.asyncCommit .bulkCopy⟩,
    ⟨thread,1,0,0⟩,rfl,rfl,rfl⟩,
    ⟨descriptorPoint,⟨thread,1,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rintro ⟨middle,hcommit,_,hafter⟩
  have hm := only_bulk_commit kind middle hcommit
  subst middle
  exact (graph kind).po_irreflexive 4 hafter

theorem descriptor_commit_ranks (kind : AsyncCompletionKind) :
    (graph kind).commitsBefore .bulkCopy 4 = 0 ∧
      (graph kind).commitsBefore .bulkCopy 5 = 1 := by
  classical
  constructor <;>
    norm_num [ExecutionGraph.commitsBefore,ExecutionGraph.isCommit,
      ExecutionGraph.po,ExecutionGraph.programPoint,ExecutionGraph.event?,
      graph,descriptorEvent,dataEvent,Event.programPoint,EventOrigin.programPoint,
      descriptorPoint,dataPoint,ProgramPoint.before,List.range_succ]

theorem descriptor_is_in_completed_bulk_group (kind : AsyncCompletionKind) :
    (graph kind).requiredGroup 0 5 := by
  refine ⟨descriptorPoint,descriptorIssue,⟨thread,2,0,0⟩,⟨.bulkCopy,0,kind⟩,4,
    rfl,rfl,rfl,descriptor_first_commit kind,
    ⟨⟨thread,1,0,0⟩,⟨thread,2,0,0⟩,rfl,rfl,rfl,by decide⟩,?_⟩
  rw [(descriptor_commit_ranks kind).1,(descriptor_commit_ranks kind).2]
  change 0 + 0 < 1
  decide

theorem descriptor_read_is_complete (kind : AsyncCompletionKind) :
    (graph kind).groupCompletionOrder 2 5 := by
  refine ⟨0,⟨thread,2,0,0⟩,⟨.bulkCopy,0,kind⟩,descriptorOperation,
    descriptor_is_in_completed_bulk_group kind,
    ⟨descriptorPoint,descriptorIssue,descriptorEvent,rfl,rfl,rfl⟩,rfl,rfl,?_⟩
  cases kind
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl,rfl⟩

theorem completed_descriptor_read_precedes_generic_reuse (kind : AsyncCompletionKind) :
    (graph kind).bulkGroupCompletionCause (graph kind).po ⟨0,0⟩ 2 6 := by
  apply ExecutionGraph.completed_tensor_map_read_before_generic_reuse
    (graph kind) (graph kind).po ⟨0,0⟩ 2 5 6
    ⟨thread,2,0,0⟩ ⟨.bulkCopy,0,kind⟩ descriptorOperation
    ⟨.global 0,0⟩ ⟨.global 0,0⟩ rfl rfl (descriptor_read_is_complete kind)
    rfl rfl rfl rfl ⟨descriptorOperation,rfl,rfl⟩ ⟨reuseOperation,rfl,rfl⟩
  · exact ⟨rfl,descriptorOperation,descriptorAccess,rfl,Or.inl rfl,rfl,by decide,by decide⟩
  · exact ⟨rfl,reuseOperation,reuseAccess,rfl,Or.inr rfl,rfl,by decide,by decide⟩
  · exact Or.inl ⟨rfl,⟨thread,2,0,0⟩,⟨thread,3,0,0⟩,rfl,rfl,rfl,by decide⟩

theorem even_full_bulk_wait_does_not_complete_mbarrier_data :
    ¬ (graph .full).groupCompletionOrder 3 5 :=
  ExecutionGraph.mbarrier_effect_not_group_completed (graph .full)
    (issue_identities_are_valid .full) 1 3 5 dataPoint dataIssue barrier 16
    rfl rfl ⟨dataPoint,dataIssue,dataEvent,rfl,rfl,rfl⟩

theorem descriptor_completion_does_not_refresh_future_tensormap
    (base : Rel Nat) :
    ¬ (graph .read).completionProxyPreservedBase base ⟨0,0⟩ 6 2 :=
  ExecutionGraph.completion_proxy_does_not_refresh_tensormap
    (graph .read) base ⟨0,0⟩ 6 2 ⟨descriptorOperation,rfl,rfl⟩

/- This is a descriptor/data identity and completion component fixture,
not a complete Tma2D execution or full-Consistent tensor-copy kernel. -/
end PTX.Tests.TensorMapCompletion
