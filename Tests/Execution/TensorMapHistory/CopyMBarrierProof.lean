import Tests.Execution.TensorMapHistory.AsyncIssueProof
import Tests.Execution.TensorMapHistory.ControlProtocolProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem no_copy_mbarrier_arrival (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (issue arrival : Nat) :
    ¬(w.graph (.stream (history profile first second) memoryPlan)).copyMBarrierArrivalOf issue arrival := by
  rintro ⟨point,record,_,_,_,selected,completion,_⟩
  rcases actual_issue_inventory w profile first second issue point record selected with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp [dataIssueRecord,descriptorIssueRecord] at completion

theorem no_copy_mbarrier_reserve (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (issue reserve : Nat) :
    ¬(w.graph (.stream (history profile first second) memoryPlan)).copyMBarrierReserveOf issue reserve := by
  rintro ⟨point,record,_,_,_,_,selected,completion,_⟩
  rcases actual_issue_inventory w profile first second issue point record selected with
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
    simp [dataIssueRecord,descriptorIssueRecord] at completion

/-- This protocol is checked in full. Its unused arrival/reservation forms
are absent in the actual source,while the SAME nonempty mbarrier matching
continues to validate the TMA transaction path. -/
theorem actual_copy_mbarrier_protocol (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).CopyMBarrierProtocol barrierMatching := by
  constructor
  · intro issue point record address increment selected completion
    rcases actual_issue_inventory w profile first second issue point record selected with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [dataIssueRecord,descriptorIssueRecord] at completion
  · intro issue a b actual _
    exact False.elim (no_copy_mbarrier_arrival w profile first second issue a actual)
  · intro issue point record address selected completion
    rcases actual_issue_inventory w profile first second issue point record selected with
        ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;>
      simp [dataIssueRecord,descriptorIssueRecord] at completion
  · intro issue a b actual _
    exact False.elim (no_copy_mbarrier_reserve w profile first second issue a actual)
  · intro issue reserve arrival actual _
    exact False.elim (no_copy_mbarrier_reserve w profile first second issue reserve actual)
  · intro id event control count drop tx noComplete token selected asynchronous kind operation
    have found : (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? id=some control := by
      simp only [ExecutionGraph.mbarrier?,selected,kind]
    rcases actual_control_inventory w profile first second id control found with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [initRecord,arriveRecord,completeRecord,waitRecord,invalidRecord] at operation
    have same : event=arriveEvent := Option.some.inj (selected.symm.trans (actual_arrive_control_event w profile first second))
    subst event
    simp [arriveEvent,controlEvent,EventOrigin.asyncIdentity?] at asynchronous
  · intro id control count selected operation
    rcases actual_control_inventory w profile first second id control selected with
        ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp [initRecord,arriveRecord,completeRecord,waitRecord,invalidRecord] at operation

#print axioms actual_copy_mbarrier_protocol
end PTX.Model.Tests.TensorMapHistory
