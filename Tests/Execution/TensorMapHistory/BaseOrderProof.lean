import Tests.Execution.TensorMapHistory.EventOrdinalProof
import Tests.Execution.TensorMapHistory.ReleaseInventoryProof
import Tests.Execution.TensorMapHistory.ControlProtocolProof
import Common.Proof.Composition.SequentialCutOrderRules
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

theorem actual_mbarrier_sw_forward (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (x y : Nat)
    (edge : (w.graph (.stream (history profile first second) memoryPlan)).mbarrierPhaseSW barrierMatching x y) : x<y := by
  obtain ⟨object,i,j,_,_,_,_,left,right,before,_⟩:=edge
  obtain ⟨rfl,positionsP⟩:=barrier_history_positions object i x left
  have positionsQ:=(barrier_history_positions barrierObject j y right).2
  rcases positionsP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases positionsQ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

theorem actual_no_copy_read_write_order (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (x y : Nat) :
    ¬(w.graph (.stream (history profile first second) memoryPlan)).copyReadWriteOrder x y := by
  rintro ⟨issue,point,record,_,_,selected,family,_⟩
  rcases actual_issue_inventory w profile first second issue point record selected with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ <;> cases family

theorem actual_no_group_completion_order (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (x y : Nat) :
    ¬(w.graph (.stream (history profile first second) memoryPlan)).groupCompletionOrder x y := by
  rintro ⟨issue,point,record,operation,_,_,wait,_⟩
  rw [HistoryEvents.no_asyncWait _ (actual_history_vocabulary w profile first second)] at wait
  cases wait

theorem actual_no_wgmma_read (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (operation read : Nat) :
    ¬(w.graph (.stream (history profile first second) memoryPlan)).wgmmaReadOf operation read := by
  rintro ⟨issue,memory,⟨point,n,record,issuePoint,issueRecord,selected,_⟩,_⟩
  rw [HistoryEvents.no_wgmmaIssue _ (actual_history_vocabulary w profile first second)] at selected
  cases selected

theorem actual_no_wgmma_proxy_order (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) (x y : Nat) :
    ¬(w.graph (.stream (history profile first second) memoryPlan)).wgmmaProxyFenceOrder x y := by
  rintro ⟨operation,event,fence,memory,access,read,_⟩
  exact actual_no_wgmma_read w profile first second operation y read

theorem history_ordinary_sw_forward (profile : MachineProfile) (first second : BitVec 64)
    (x y : Nat) (edge : (historyGraph profile first second).ordinarySW
      (historyWitness profile first second).barriers x y) : x<y := by
  let w:=historyWitness profile first second
  rcases edge with sc | barrier | release | completion
  · exact False.elim sc
  · obtain ⟨a,b,p,q,ua,ub,found,_,_,_,kind,_⟩:=barrier
    have vocabulary:=actual_history_vocabulary w profile first second x a found
    simp [HistoryEvent,kind] at vocabulary
  · obtain ⟨write,read,pattern,_⟩:=release
    exact False.elim (actual_no_release_pattern w profile first second x write pattern)
  · exact actual_completion_forward w profile first second x y completion

theorem history_copy_order_forward (profile : MachineProfile) (first second : BitVec 64)
    (x y : Nat) (edge : (historyGraph profile first second).copyAwareOrder
      (historyWitness profile first second).barriers barrierMatching x y) : x<y := by
  let w:=historyWitness profile first second
  rcases edge with ordinary | release | barrier | issue | copy | group
  · exact history_ordinary_sw_forward profile first second x y ordinary
  · obtain ⟨write,read,pattern,_⟩:=release
    rcases pattern with ordinary | asynchronous
    · exact False.elim (actual_no_release_pattern w profile first second x write ordinary)
    · exact False.elim (actual_no_async_release_pattern w profile first second x write asynchronous)
  · exact actual_mbarrier_sw_forward w profile first second x y barrier
  · exact actual_async_issue_forward w profile first second x y issue
  · exact False.elim (actual_no_copy_read_write_order w profile first second x y copy)
  · exact False.elim (actual_no_group_completion_order w profile first second x y group)

theorem history_copy_base_forward (profile : MachineProfile) (first second : BitVec 64)
    (x y : Nat) (edge : (historyGraph profile first second).copyAwareBaseCausality
      (historyWitness profile first second).barriers barrierMatching x y) : x<y := by
  induction edge with
  | edge step=>
    rcases step with before | order
    · exact actual_po_forward (historyWitness profile first second) profile first second _ _ before
    · exact history_copy_order_forward profile first second _ _ order
  | tail _ step ih=>
    apply Nat.lt_trans ih
    rcases step with before | order
    · exact actual_po_forward (historyWitness profile first second) profile first second _ _ before
    · exact history_copy_order_forward profile first second _ _ order

theorem history_original_base_forward (profile : MachineProfile) (first second : BitVec 64)
    (x y : Nat) (edge : (historyGraph profile first second).wgmmaAwareBaseCausality
      (historyWitness profile first second).barriers barrierMatching x y) : x<y := by
  induction edge with
  | edge step=>
    rcases step with copy | fence
    · exact history_copy_base_forward profile first second _ _ copy
    · exact False.elim (actual_no_wgmma_proxy_order (historyWitness profile first second)
        profile first second _ _ fence)
  | tail _ step ih=>
    apply Nat.lt_trans ih
    rcases step with copy | fence
    · exact history_copy_base_forward profile first second _ _ copy
    · exact False.elim (actual_no_wgmma_proxy_order (historyWitness profile first second)
        profile first second _ _ fence)

/-- Every edge of the REAL stream base (all original protocol edges, API and
output cuts) respects a strict measure. The converse is never asserted. -/
theorem history_stream_base_forward (profile : MachineProfile) (first second : BitVec 64)
    (x y : Nat) (edge : (historyWitness profile first second).base
      (.stream (history profile first second) memoryPlan) x y) : x<y := by
  change Rel.TC _ x y at edge
  induction edge with
  | edge step=>
    rcases step with original | api | output
    · exact history_original_base_forward profile first second _ _ original
    · exact (history profile first second).api_forward _ _ api
    · exact (history profile first second).output_cut_forward _ _ output
  | tail _ step ih=>
    apply Nat.lt_trans ih
    rcases step with original | api | output
    · exact history_original_base_forward profile first second _ _ original
    · exact (history profile first second).api_forward _ _ api
    · exact (history profile first second).output_cut_forward _ _ output

theorem history_mbarrier_serialization (profile : MachineProfile) (first second : BitVec 64) :
    ExecutionGraph.mbarrierCausalityCompatible barrierMatching
      ((historyWitness profile first second).base (.stream (history profile first second) memoryPlan)) := by
  intro object i j x y left right edge
  have before:=history_stream_base_forward profile first second x y edge
  obtain ⟨rfl,positionsP⟩:=barrier_history_positions object i x left
  have positionsQ:=(barrier_history_positions barrierObject j y right).2
  rcases positionsP with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
    rcases positionsQ with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega

#print axioms history_stream_base_forward
#print axioms history_mbarrier_serialization
end PTX.Model.Tests.TensorMapHistory
