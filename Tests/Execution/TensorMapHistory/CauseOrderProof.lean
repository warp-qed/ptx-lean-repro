import Tests.Execution.TensorMapHistory.BaseOrderProof
import Tests.Execution.TensorMapHistory.CopyMBarrierProof
import Common.Proof.Relations.ProxyMeasureRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem actual_wait_identity (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (id : Nat) (record : MBarrierRecord) (wait : MBarrierWaitRecord)
    (selected : (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? id=some record)
    (operation : record.operation=.wait wait) : id=183 := by
  rcases actual_control_inventory w profile first second id record selected with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    simp_all [initRecord,arriveRecord,completeRecord,waitRecord,invalidRecord]

theorem actual_async_effect_before_wait (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (issue effect waitId : Nat)
    (owned : (w.graph (.stream (history profile first second) memoryPlan)).asyncEffectOf issue effect)
    (record : MBarrierRecord) (wait : MBarrierWaitRecord)
    (selected : (w.graph (.stream (history profile first second) memoryPlan)).mbarrier? waitId=some record)
    (operation : record.operation=.wait wait) : effect<waitId := by
  have waitIndex:=actual_wait_identity w profile first second waitId record wait selected operation
  obtain ⟨point,issueRecord,event,issued,found,identity⟩:=owned
  have ordinal:=actual_event_ordinals w profile first second effect event found
  rcases actual_issue_inventory w profile first second issue point issueRecord issued with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  all_goals
    cases origin : event.origin <;>
      simp [origin,EventOrigin.asyncIdentity?,dataIssueRecord,descriptorIssueRecord] at identity
    simp [ordinalShape,origin] at ordinal
    omega

theorem history_rf_forward (profile : MachineProfile) (first second : BitVec 64)
    (byte : PhysicalByte) (write read : Nat)
    (selected : (historyGraph profile first second).rf byte (.event write) read) : write<read :=
  ForwardSingleWriter.rf_forward (baseGraph profile first second).toByteGraph byte write read selected

theorem history_observation_forward (profile : MachineProfile) (first second : BitVec 64)
    (write read : Nat)
    (observed : (historyGraph profile first second).toByteGraph.Observation
      (historyGraph profile first second).po write read) : write<read :=
  ExecutionGraph.observation_forward_of_rf_forward _ (history_rf_forward profile first second)
    write read observed

theorem history_sync_forward (profile : MachineProfile) (first second : BitVec 64)
    (x y : Nat) (edge : (historyWitness profile first second).synchronization
      (.stream (history profile first second) memoryPlan) x y) : x<y := by
  rcases edge with completion | output
  · exact actual_completion_forward (historyWitness profile first second) profile first second x y completion
  · exact (history profile first second).output_cut_forward x y output

theorem history_bulk_cause_forward (profile : MachineProfile) (first second : BitVec 64)
    (byte : PhysicalByte) (x y : Nat)
    (edge : (historyGraph profile first second).bulkCompletionCause barrierMatching
      ((historyWitness profile first second).base (.stream (history profile first second) memoryPlan)) byte x y) : x<y := by
  let w:=historyWitness profile first second
  let g:=historyGraph profile first second
  obtain ⟨waitId,ax,ay,⟨issue,record,owned,_,observed,_⟩,_,_,_,_,leg⟩:=edge
  obtain ⟨control,wait,selected,operation,_⟩:=g.bulk_completion_wait_is_true barrierMatching issue waitId observed
  have before:=actual_async_effect_before_wait w profile first second issue x waitId owned control wait selected operation
  exact Nat.lt_trans before (g.generic_proxy_leg_lt _
    (history_stream_base_forward profile first second) waitId y ax ay leg)

theorem history_no_copy_mbarrier_cause (profile : MachineProfile) (first second : BitVec 64)
    (byte : PhysicalByte) (x y : Nat) :
    ¬(historyGraph profile first second).copyMBarrierCause barrierMatching
      ((historyWitness profile first second).base (.stream (history profile first second) memoryPlan)) byte x y := by
  rintro ⟨waitId,ax,ay,⟨issue,arrivalIssue,arrival,record,_,_,tracks,_⟩,_⟩
  obtain ⟨point,issueRecord,selected,family,_⟩:=tracks
  rcases actual_issue_inventory (historyWitness profile first second) profile first second issue point issueRecord selected with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> cases family

theorem history_descriptor_completion_forward (profile : MachineProfile) (first second : BitVec 64)
    (byte : PhysicalByte) (x y : Nat)
    (edge : (historyGraph profile first second).tmaDescriptorCompletionCause barrierMatching
      ((historyWitness profile first second).base (.stream (history profile first second) memoryPlan)) byte x y) : x<y := by
  let w:=historyWitness profile first second
  let g:=historyGraph profile first second
  obtain ⟨waitId,ax,ay,completion,_,_,_,leg⟩:=edge
  obtain ⟨issue,record,descriptor,observed,_⟩:=completion
  obtain ⟨control,wait,selected,operation,_⟩:=g.bulk_completion_wait_is_true barrierMatching issue waitId observed
  obtain ⟨descriptorIssue,point,descriptorRecord,memory,_,_,_,owned,_⟩:=
    g.tma_descriptor_completion_has_actual_read issue x descriptor
  have before:=actual_async_effect_before_wait w profile first second descriptorIssue x waitId owned control wait selected operation
  exact Nat.lt_trans before (g.generic_proxy_leg_lt _
    (history_stream_base_forward profile first second) waitId y ax ay leg)

theorem history_proxy_cause_forward (profile : MachineProfile) (first second : BitVec 64)
    (byte : PhysicalByte) (x y : Nat)
    (edge : (historyGraph profile first second).wgmmaProxyPreservedForBaseAndSync barrierMatching
      ((historyWitness profile first second).base (.stream (history profile first second) memoryPlan))
      ((historyWitness profile first second).synchronization (.stream (history profile first second) memoryPlan))
      byte x y) : x<y := by
  let w:=historyWitness profile first second
  let g:=historyGraph profile first second
  rcases edge with (explicit | synchronized) | bulk | group | copy | bulkWgmma | copyWgmma | wgmma | descriptor
  · exact g.explicit_proxy_lt _ (history_stream_base_forward profile first second)
      (actual_po_forward w profile first second) (history_observation_forward profile first second) byte x y explicit
  · exact g.synchronization_proxy_lt _ (history_stream_base_forward profile first second) _
      (history_sync_forward profile first second) byte x y synchronized
  · exact history_bulk_cause_forward profile first second byte x y bulk
  · obtain ⟨waitId,point,record,_,_,selected,_⟩:=group
    have absent:=HistoryEvents.no_asyncWait _ (actual_history_vocabulary w profile first second) waitId
    have impossible:=absent.symm.trans selected
    cases impossible
  · exact False.elim (history_no_copy_mbarrier_cause profile first second byte x y copy)
  · obtain ⟨waitId,operation,_,_,_,read,_⟩:=bulkWgmma
    exact False.elim (actual_no_wgmma_read w profile first second operation y read)
  · obtain ⟨waitId,operation,_,_,_,_,read,_⟩:=copyWgmma
    exact False.elim (actual_no_wgmma_read w profile first second operation y read)
  · obtain ⟨operation,waitId,point,record,_,_,read,_⟩:=wgmma
    exact False.elim (actual_no_wgmma_read w profile first second operation x read)
  · exact history_descriptor_completion_forward profile first second byte x y descriptor

/-- Strictness of the original final byte cause. The cause itself is NOT
transitively closed; each original proxy/completion disjunct is retained. -/
theorem history_cause_forward (profile : MachineProfile) (first second : BitVec 64)
    (byte : PhysicalByte) (x y : Nat)
    (edge : (historyWitness profile first second).cause
      (.stream (history profile first second) memoryPlan) byte x y) : x<y := by
  rcases edge with direct | ⟨middle,observed,direct⟩
  · exact history_proxy_cause_forward profile first second byte x y direct
  · exact Nat.lt_trans (history_observation_forward profile first second x middle observed)
      (history_proxy_cause_forward profile first second byte middle y direct)

#print axioms history_bulk_cause_forward
#print axioms history_cause_forward
end PTX.Model.Tests.TensorMapHistory
