import Common.Proof.Execution.Collectives.BulkCompletionReuseRules
import Kernels.HopperMatmulParam.TmaCompletionHistoryProof
import Kernels.HopperMatmulParam.TmaCompletionScopeProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A real complete-tx in the phase observed by a real successful wait precedes
that wait in the opaque history. Phase ownership remains a proof obligation;
this theorem adds no Pre, consistency constraint, or issue-to-control BC edge. -/
theorem source_completion_observed_by_matching_wait
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (issuer thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (issue completion completionIndex waitId waitIndex waitClock : Nat)
    (point : ProgramPoint) (issueRecord : AsyncIssueRecord) (state : MBarrierCounts)
    (issueHere : (w.graph e).asyncIssue? issue=some (point,issueRecord))
    (emitter : point.thread=(geometry p).threadId issuer)
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (completionPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) completionIndex completion)
    (completionActive : (w.mbarriers.state (stageObject (stageIndex counter)) completionIndex).active=some state)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) waitIndex waitId)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock))
    (phase : state.primary=w.mbarriers.selectedPhase waitId) :
    (w.graph e).observesBulkCompletion w.mbarriers issue waitId ∧
    (w.graph e).bulkReleaseCompletionInScope issue waitId := by
  have ownership:=own
  obtain ⟨actualPoint,actualRecord,address,bytes,control,actualHere,completionKind,
    effect,controlHere,controlAddress,controlOperation,release,scope⟩:=ownership
  have waitRecord : (w.graph e).mbarrier? waitId=some (successfulAcquireRecord p thread counter) := by
    simp [ExecutionGraph.mbarrier?,waitHere,successfulAcquireEvent]
  have before:=graph_arrival_before_successful_wait_matching_phase
    p profile initial matrixA matrixB pre e w constraints complete
    (stageObject (stageIndex counter)) completionIndex waitIndex completion waitId
    (successfulAcquireRecord p thread counter)
    ⟨.primary,.parity (phaseWord counter),true,none⟩ state
    completionPosition waitPosition waitRecord rfl rfl rfl completionActive phase
  have completionEpoch:=graph_mbarrier_history_epoch_zero
    p profile initial matrixA matrixB pre e w constraints complete
    (stageObject (stageIndex counter)) completionIndex
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp completionPosition).1)
  have waitEpoch:=graph_mbarrier_history_epoch_zero
    p profile initial matrixA matrixB pre e w constraints complete
    (stageObject (stageIndex counter)) waitIndex
    (Nat.le_of_lt (List.getElem?_eq_some_iff.mp waitPosition).1)
  refine ⟨⟨completion,stageObject (stageIndex counter),completionIndex,waitIndex,
    control,successfulAcquireRecord p thread counter,
    ⟨.primary,.parity (phaseWord counter),true,none⟩,state,own,
    completionPosition,waitPosition,before,controlHere,waitRecord,rfl,rfl,
    completionActive,completionEpoch.trans waitEpoch.symm,
    Or.inl ⟨rfl,phase.symm⟩⟩,?_⟩
  exact ⟨completion,own,source_bulk_complete_tx_successful_wait_strong
    p profile initial e w constraints issuer thread counter issue completion waitId waitClock
    point issueRecord issueHere emitter own waitHere⟩

/-- Join actual data provenance and a real acquire on the same copy and graph.
The matrix byte-visibility proof consumes this interface. -/
theorem source_effect_acquiring_completion
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (issue effect waitId waitClock : Nat)
    (effectOf : (w.graph e).asyncEffectOf issue effect)
    (memory : ((w.graph e).memory? effect).isSome)
    (observed : (w.graph e).observesBulkCompletion w.mbarriers issue waitId)
    (inScope : (w.graph e).bulkReleaseCompletionInScope issue waitId)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock)) :
    (w.graph e).bulkAcquiringCompletion w.mbarriers effect waitId := by
  refine ⟨issue,successfulAcquireRecord p thread counter,effectOf,memory,
    observed,inScope,?_,?_⟩
  · simp [ExecutionGraph.mbarrier?,waitHere,successfulAcquireEvent]
  · rfl

#print axioms source_completion_observed_by_matching_wait
#print axioms source_effect_acquiring_completion
end HopperMatmulParam
