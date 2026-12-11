import Tests.Execution.TensorMapHistory.AsyncIssueProof
import Tests.Execution.TensorMapHistory.ControlProtocolProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem actual_bulk_complete (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).bulkCompleteTxOf 175 182 := by
  exact ⟨⟨thread 1,6,0,0⟩,dataIssueRecord,barrierAddress,16,completeRecord,
    actual_data_issue_record w profile first second,rfl,
    ⟨⟨thread 1,6,0,0⟩,dataIssueRecord,completeEvent,
      actual_data_issue_record w profile first second,actual_complete_control_event w profile first second,rfl⟩,
    actual_complete_record w profile first second,rfl,rfl,rfl,rfl⟩

theorem actual_bulk_complete_identity (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (issue id : Nat)
    (actual : (w.graph (.stream (history profile first second) memoryPlan)).bulkCompleteTxOf issue id) : id=182 := by
  obtain ⟨_,_,_,_,control,_,_,_,selected,_,operation,_⟩:=actual
  rcases actual_control_inventory w profile first second id control selected with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp [initRecord,arriveRecord,completeRecord,waitRecord,invalidRecord] at operation
  rfl

/-- All three original completion-protocol fields are discharged on the
real common graph: every applicable issue completes,completion is unique,
and every asynchronous complete-tx has actual issuing provenance. -/
theorem actual_bulk_completion_protocol (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).BulkCompletionProtocol := by
  constructor
  · intro issue point record address bytes selected completion
    rcases actual_issue_inventory w profile first second issue point record selected with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact ⟨182,actual_bulk_complete w profile first second⟩
    · simp [descriptorIssueRecord] at completion
  · intro issue a b left right
    exact (actual_bulk_complete_identity w profile first second issue a left).trans
      (actual_bulk_complete_identity w profile first second issue b right).symm
  · intro id event record count selected asynchronous kind operation
    have control : (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? id=some record := by
      simp only [ExecutionGraph.mbarrier?,selected,kind]
    rcases actual_control_inventory w profile first second id record control with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [initRecord,arriveRecord,completeRecord,waitRecord,invalidRecord] at operation
    exact ⟨175,actual_bulk_complete w profile first second⟩

theorem actual_wait_observes_bulk_completion (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).observesBulkCompletion barrierMatching 175 183 := by
  exact ⟨182,barrierObject,2,3,completeRecord,waitRecord,⟨.primary,.parity 0,true,none⟩,
    ⟨.v0,0,0,1,0,16,false,0⟩,actual_bulk_complete w profile first second,rfl,rfl,by decide,
    actual_complete_record w profile first second,actual_wait_record w profile first second,
    rfl,rfl,rfl,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem actual_completion_in_wait_scope (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).strong 182 183 := by
  exact ⟨completeEvent,waitEvent,actual_complete_control_event w profile first second,
    actual_wait_control_event w profile first second,
    ⟨Or.inr (Or.inr ⟨.cluster,.cta,rfl,rfl,rfl,rfl⟩),rfl⟩⟩

/-- Data completion grants this acquiring wait its original instruction-
specific visibility. No issue→complete-tx edge is added to transitive base. -/
theorem actual_bulk_data_acquired (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (effect : Nat)
    (actual : (w.graph (.stream (history profile first second) memoryPlan)).asyncEffectOf 175 effect)
    (memory : ((w.graph (.stream (history profile first second) memoryPlan)).memory? effect).isSome) :
    (w.graph (.stream (history profile first second) memoryPlan)).bulkAcquiringCompletion barrierMatching effect 183 := by
  exact ⟨175,waitRecord,actual,memory,actual_wait_observes_bulk_completion w profile first second,
    ⟨182,actual_bulk_complete w profile first second,actual_completion_in_wait_scope w profile first second⟩,
    actual_wait_record w profile first second,rfl⟩

#print axioms actual_bulk_completion_protocol
#print axioms actual_wait_observes_bulk_completion
#print axioms actual_bulk_data_acquired
end PTX.Model.Tests.TensorMapHistory
