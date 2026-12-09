import Common.Proof.Relations.BulkCompletionCoherenceRules
import Kernels.HopperMatmulParam.TmaAcquiringCompletionProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Source-derived noMixed activates the existing Coherence law on this SAME
candidate. An actual TMA write cannot be observed by a successful acquiring
wait preceding that copy's own issue. This excludes a future-copy completion
from justifying such an earlier wait, without assuming a correct Oracle,
enrollment phase, UB-freedom, NTA, or issue-to-control BC edge. -/
theorem source_tma_acquiring_wait_not_before_own_issue
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8)
    (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (byte : PhysicalByte) (value : SymbolicByte) (effect waitId issue : Nat)
    (address : ByteAddress)
    (acquired : (w.graph e).bulkAcquiringCompletion w.mbarriers effect waitId)
    (write : (w.graph e).toByteGraph.writes effect byte value)
    (access : (w.graph e).accessesAddress effect address byte)
    (asyncProxy : (w.graph e).memoryProxy effect .async)
    (ownData : (w.graph e).asyncIssueOrder issue effect) :
    ¬ (w.graph e).po waitId issue := by
  exact (w.graph e).bulk_acquiring_wait_not_before_own_issue w.barriers w.mbarriers
    (candidate_memory_laws_of_pre p profile initial matrixA matrixB pre e complete w constraints)
    byte value effect waitId issue address acquired write access asyncProxy ownData

#print axioms source_tma_acquiring_wait_not_before_own_issue

/-- A concrete phase exclusion, rather than an assumed enrollment rule:
the own completion cannot belong to the phase observed by a real successful
wait that precedes this copy's issue. The proof uses only actual endpoints,
the original opaque history and the already enabled Coherence law. -/
theorem source_completion_phase_ne_wait_before_issue
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8)
    (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (issuer thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (issue completion completionIndex waitId waitIndex waitClock effect : Nat)
    (point : ProgramPoint) (issueRecord : AsyncIssueRecord) (state : MBarrierCounts)
    (byte : PhysicalByte) (value : SymbolicByte) (address : ByteAddress)
    (issueHere : (w.graph e).asyncIssue? issue=some (point,issueRecord))
    (emitter : point.thread=(geometry p).threadId issuer)
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (completionPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) completionIndex completion)
    (completionActive : (w.mbarriers.state (stageObject (stageIndex counter)) completionIndex).active=some state)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) waitIndex waitId)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock))
    (write : (w.graph e).toByteGraph.writes effect byte value)
    (access : (w.graph e).accessesAddress effect address byte)
    (asyncProxy : (w.graph e).memoryProxy effect .async)
    (ownData : (w.graph e).asyncIssueOrder issue effect)
    (before : (w.graph e).po waitId issue) :
    state.primary ≠ w.mbarriers.selectedPhase waitId := by
  intro phase
  obtain ⟨observed,inScope⟩:=source_completion_observed_by_matching_wait
    p profile initial matrixA matrixB pre e w constraints complete issuer thread counter
    issue completion completionIndex waitId waitIndex waitClock point issueRecord state
    issueHere emitter own completionPosition completionActive waitPosition waitHere phase
  have memory : ((w.graph e).memory? effect).isSome:=ownData.2.1
  have acquired:=source_effect_acquiring_completion p profile initial e w thread counter
    issue effect waitId waitClock ownData.1 memory observed inScope waitHere
  exact source_tma_acquiring_wait_not_before_own_issue
    p profile initial matrixA matrixB pre e w constraints complete byte value effect waitId issue
    address acquired write access asyncProxy ownData before

#print axioms source_completion_phase_ne_wait_before_issue

end HopperMatmulParam
