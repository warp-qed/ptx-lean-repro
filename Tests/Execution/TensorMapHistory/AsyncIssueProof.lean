import Tests.Execution.TensorMapHistory.ProjectionProof
import Tests.Execution.TensorMapHistory.PublicationEventProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

def dataIssueRecord : AsyncIssueRecord := ⟨⟨thread 1,6,0⟩,.mbarrier barrierAddress 16⟩
def dataIssueEvent : Event SymbolicByte := ⟨.program ⟨thread 1,6,0,0⟩,.asyncIssue dataIssueRecord⟩
def issueOf (event : Event SymbolicByte) : Option (ProgramPoint × AsyncIssueRecord) :=
  match event.origin,event.kind with
  | .program point,.asyncIssue record=>some (point,record)
  | _,_=>none

theorem actual_issue_lookup (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (index : Nat) :
    (w.graph (.stream (history profile first second) memoryPlan)).asyncIssue? index=
      if index<9 then projectionAt issueOf producerCore index
      else if index-9<160 then none
      else if index-9-160<21 then projectionAt issueOf (consumerCore first second) (index-9-160)
      else none := by
  have projected : (w.graph (.stream (history profile first second) memoryPlan)).asyncIssue? index=
      projectionAt issueOf (w.graph (.stream (history profile first second) memoryPlan)).events index := by
    unfold ExecutionGraph.asyncIssue? ExecutionGraph.event? projectionAt
    cases (w.graph (.stream (history profile first second) memoryPlan)).events[index]? with
    | none=>rfl
    | some event=>
      rcases event with ⟨origin,kind⟩
      cases origin <;> cases kind <;> rfl
  rw [projected,actual_history_projection issueOf (by intros;rfl)]

theorem producer_issues_absent (index : Nat) : projectionAt issueOf producerCore index=none := by
  rcases index with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (restIndex))))))))) <;>
    simp [projectionAt,issueOf,producerCore,producerEvents,producerReleased,MachineState.TensorMapReplaceData.events,MachineState.TensorMapReplaceData.readOperation,MachineState.TensorMapReplaceData.writeOperation,producerUpdated,
      producerParameters,producerFirst,producerStart,parameterResult,MachineState.initial,
      MachineState.advance,MachineState.emitMemory,MachineState.write]

theorem consumer_core_issues (first second : BitVec 64) (index : Nat)
    (point : ProgramPoint) (record : AsyncIssueRecord)
    (actual : projectionAt issueOf (consumerCore first second) index=some (point,record)) :
    (index=7 ∧ point=⟨thread 1,6,0,0⟩ ∧ record=dataIssueRecord) ∨
      (index=8 ∧ point=⟨thread 1,6,1,0⟩ ∧ record=descriptorIssueRecord) := by
  rcases index with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | (restIndex))))))))))))))))))))) <;>
    simp_all [projectionAt,issueOf,consumerCore,consumerEvents,consumerInvalidated,consumerSecond,
      consumerFirst,sharedResult,consumerBranched,consumerWaited,consumerCopied,consumerArrived,
      consumerAsyncFence,consumerInitialized,consumerAcquired,consumerParameter,consumerStart,
      MachineState.initial,MachineState.advance,MachineState.emitMemory,MachineState.write,
      parameterResult,controlEvent,tma2DEvents,consumerEffects,descriptorEvent,newMap,oldMap,
      TensorMap2D.transferBytes,TensorMap2D.elements,TensorMap2D.rows,TensorElementType.bytes,
      dataIssueRecord,descriptorIssueRecord,barrierOperand]

theorem actual_issue_inventory (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (index : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (actual : (w.graph (.stream (history profile first second) memoryPlan)).asyncIssue? index=some (point,record)) :
    (index=176 ∧ point=⟨thread 1,6,0,0⟩ ∧ record=dataIssueRecord) ∨
      (index=177 ∧ point=⟨thread 1,6,1,0⟩ ∧ record=descriptorIssueRecord) := by
  rw [actual_issue_lookup] at actual
  split at actual
  · rw [producer_issues_absent] at actual
    cases actual
  · rename_i afterProducer
    split at actual
    · cases actual
    · rename_i afterObserver
      split at actual
      · rcases consumer_core_issues first second _ point record actual with
          ⟨position,rfl,rfl⟩ | ⟨position,rfl,rfl⟩
        · exact Or.inl ⟨by omega,rfl,rfl⟩
        · exact Or.inr ⟨by omega,rfl,rfl⟩
      · cases actual

theorem actual_data_issue_event (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).event? 176=some dataIssueEvent := by
  apply graph_consumer_lookup w profile first second 7
  rw [consumer_observed_events]
  rfl

theorem actual_data_issue_record (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).asyncIssue? 176=
      some (⟨thread 1,6,0,0⟩,dataIssueRecord) := by
  simp only [ExecutionGraph.asyncIssue?,actual_data_issue_event,dataIssueEvent]

#print axioms actual_issue_inventory
#print axioms actual_data_issue_record
end PTX.Model.Tests.TensorMapHistory
