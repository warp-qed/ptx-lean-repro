import Tests.Execution.TensorMapHistory.AsyncIssueProof
import Tests.Execution.TensorMapHistory.IdentityProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem actual_async_origins (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    asyncOrigins (w.graph (.stream (history profile first second) memoryPlan)).events=consumerAsyncOrigins := by
  rw [actual_history_events]
  simp only [asyncOrigins_append,observer_origins_absent,producer_origins,consumer_origins,
    List.append_nil,List.nil_append]

theorem actual_descriptor_issue_record (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).asyncIssue? 177=
      some (⟨thread 1,6,1,0⟩,descriptorIssueRecord) := by
  simp only [ExecutionGraph.asyncIssue?,actual_descriptor_issue_event,descriptorIssueEvent]

theorem actual_async_identity_rules (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).AsyncIdentityRules := by
  constructor
  · intro id point record selected
    rcases actual_issue_inventory w profile first second id point record selected with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> exact ⟨rfl,rfl⟩
  · intro a b p q ra rb left right same
    rcases actual_issue_inventory w profile first second a p ra left with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      rcases actual_issue_inventory w profile first second b q rb right with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp_all [dataIssueRecord,descriptorIssueRecord]
  · intro id event identity selected origin
    have member : event∈(w.graph (.stream (history profile first second) memoryPlan)).events :=
      List.mem_iff_getElem?.mpr ⟨id,selected⟩
    have projected : event.origin∈asyncOrigins (w.graph (.stream (history profile first second) memoryPlan)).events :=
      List.mem_filterMap.mpr ⟨event,member,(Event.asyncOrigin?_some event event.origin).mpr
        ⟨rfl,by rw [origin];rfl⟩⟩
    rw [actual_async_origins] at projected
    simp only [consumerAsyncOrigins,List.mem_cons,List.not_mem_nil,or_false] at projected
    rcases projected with located | located | located | located | located | located
    · exact ⟨177,⟨⟨thread 1,6,1,0⟩,descriptorIssueRecord,event,
        actual_descriptor_issue_record w profile first second,selected,by rw [located];rfl⟩⟩
    all_goals exact ⟨176,⟨⟨thread 1,6,0,0⟩,dataIssueRecord,event,
      actual_data_issue_record w profile first second,selected,by rw [located];rfl⟩⟩

#print axioms actual_async_identity_rules
end PTX.Model.Tests.TensorMapHistory
