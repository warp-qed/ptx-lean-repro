import Tests.Execution.TensorMapHistory.PublicationEventProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- The descriptor's real asynchronous agent is ordered after its own
actual issue. This uses the common copy-aware base; the implicit complete-tx
control event is not placed into that transitive data-issue relation. -/
theorem actual_descriptor_issue_order (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    (w.graph (.stream (history profile first second) memoryPlan)).asyncIssueOrder 177 178 := by
  have issue : (w.graph (.stream (history profile first second) memoryPlan)).asyncIssue? 177=
      some (⟨thread 1,6,1,0⟩,descriptorIssueRecord) := by
    simp only [ExecutionGraph.asyncIssue?,actual_descriptor_issue_event,descriptorIssueEvent]
  refine ⟨⟨⟨thread 1,6,1,0⟩,descriptorIssueRecord,descriptorEvent,issue,
    actual_descriptor_read_event w profile first second,rfl⟩,?_,
    ⟨thread 1,6,1,0⟩,descriptorIssueRecord,issue,by decide⟩
  simp only [ExecutionGraph.memory?,actual_descriptor_read_event,descriptorEvent,Event.memory?]
  rfl

theorem actual_acquire_before_descriptor_read (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    w.base (.stream (history profile first second) memoryPlan) 172 178 := by
  let g:=w.graph (.stream (history profile first second) memoryPlan)
  have issue : g.copyAwareBaseCausality w.barriers w.mbarriers 177 178 :=
    Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (actual_descriptor_issue_order w profile first second))))))
  have lifted:=w.original_base_into_stream_base (history profile first second) memoryPlan 177 178
    (g.copy_aware_base_subset_wgmma_base w.barriers w.mbarriers issue)
  exact w.stream_base_transitive (history profile first second) memoryPlan
    (w.stream_po_into_base (history profile first second) memoryPlan 172 177
      (actual_acquire_before_descriptor_issue w profile first second)) lifted

theorem actual_release_before_finish (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    w.base (.stream (history profile first second) memoryPlan) 6 8 := by
  have completed : (w.graph (.stream (history profile first second) memoryPlan)).completionSW 7 8 :=
    Or.inl ⟨⟨.program ⟨thread 0,5,0,0⟩,.threadExit⟩,
      ⟨.boundary (geometry 0).launch,.boundary .kernelEnd⟩,⟨thread 0,5,0,0⟩,(geometry 0).launch,
      actual_producer_exit_event w profile first second,actual_producer_end_event w profile first second,
      rfl,rfl,rfl,rfl,rfl⟩
  exact w.stream_base_transitive (history profile first second) memoryPlan
    (w.stream_po_into_base (history profile first second) memoryPlan 6 7
      (actual_release_before_exit w profile first second))
    (w.stream_completion_into_base (history profile first second) memoryPlan 7 8 completed)

theorem actual_start_before_acquire_base (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    w.base (.stream (history profile first second) memoryPlan) 169 172 := by
  have started : (w.graph (.stream (history profile first second) memoryPlan)).completionSW 169 170 :=
    Or.inr (Or.inr (Or.inl
      ⟨⟨.boundary (geometry 1).launch,.boundary .kernelStart⟩,
        ⟨.program ⟨thread 1,0,0,0⟩,.threadStart⟩,⟨thread 1,0,0,0⟩,(geometry 1).launch,
        actual_consumer_start_event w profile first second,actual_consumer_thread_start_event w profile first second,
        rfl,rfl,rfl,rfl,rfl⟩))
  exact w.stream_base_transitive (history profile first second) memoryPlan
    (w.stream_completion_into_base (history profile first second) memoryPlan 169 170 started)
    (w.stream_po_into_base (history profile first second) memoryPlan 170 172
      (actual_start_before_acquire w profile first second))

/-- Release→real end/start API→acquire, followed by the actual TMA descriptor
agent. This theorem does not assume a Consistent execution or a fresh Oracle. -/
theorem actual_release_before_acquire (w : ConsistencyWitness) (profile : MachineProfile)
    (first second : BitVec 64) :
    w.base (.stream (history profile first second) memoryPlan) 6 172 := by
  exact w.stream_base_transitive (history profile first second) memoryPlan
    (actual_release_before_finish w profile first second)
    (w.stream_base_transitive (history profile first second) memoryPlan
      (w.actual_api_into_stream_base (history profile first second) memoryPlan 8 169
        (history_actual_api profile first second))
      (actual_start_before_acquire_base w profile first second))

#print axioms actual_descriptor_issue_order
#print axioms actual_acquire_before_descriptor_read
#print axioms actual_release_before_acquire
end PTX.Model.Tests.TensorMapHistory
