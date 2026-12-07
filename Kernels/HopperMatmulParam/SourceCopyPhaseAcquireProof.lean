import Kernels.HopperMatmulParam.SourceConsumerWaitPhaseProof
import Kernels.HopperMatmulParam.TmaAcquiringCompletionProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A tile's own actual completion is observed by any consumer's actual
successful acquire for that tile. Both phase equalities are derived from
the same full candidate and source traces, with the original numerical Pre. -/
theorem source_copy_observed_by_consumer_wait
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (producerSnapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (issue completion completionIndex : Nat) (state : MBarrierCounts)
    (issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (generationStage site.1)) completionIndex completion)
    (active : (w.mbarriers.state (stageObject (generationStage site.1))
      completionIndex).active=some state)
    (thread : ThreadCoord (geometry p))
    (snapshot : RawExecutionSnapshot p initial profile thread
      (e.execution.oracle thread) (e.execution.steps thread))
    (log : List SourceIteration) (tests : SourceIterationTrace p.slices 0 log)
    (cta : sourceCtaPoints false (e.execution.finalState thread).events=
      [sourceCtaPoint p thread (firstBarrierSteps p thread+1)]++
        log.map (fun iteration=>sourceCtaPoint p thread iteration.2))
    (counter : BitVec 32) (clock : Nat) (inLog : (counter,clock)∈log)
    (tile : site.1=counter.toNat) (waitId waitClock waitIndex : Nat)
    (waitHere : (w.graph e).event? waitId=some (successfulAcquireEvent p thread counter waitClock))
    (difference : waitClock+10=clock)
    (waitPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (stageIndex counter)) waitIndex waitId) :
    (w.graph e).observesBulkCompletion w.mbarriers issue waitId ∧
    (w.graph e).bulkReleaseCompletionInScope issue waitId := by
  have phase:=source_copy_completion_phase p profile initial a b pre e w constraints admitted
    complete producerSnapshot inventory site member issue completion completionIndex state
    issueEvent own position active
  have selected:=source_consumer_inventory_wait_phase p profile initial a b pre e w constraints
    admitted complete thread snapshot producerSnapshot log tests cta counter clock inLog
      waitId waitClock waitHere difference
  have stage : generationStage site.1=stageIndex counter := by
    apply Fin.ext
    change site.1%2=counter.toNat%2
    rw [tile]
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩
  let record : AsyncIssueRecord:=
    ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
      .mbarrier (objectAddress p (coord p 0) (generationStage site.1))
        (roleTransferBytes site.2.1)⟩
  have issueHere : (w.graph e).asyncIssue? issue=some (point,record) := by
    simp only [ExecutionGraph.asyncIssue?,issueEvent,SourceCopySite.event,sourceCopyIssueAt,point,record]
  have actualPosition:=position
  have actualActive:=active
  rw [stage] at actualPosition actualActive
  exact source_completion_observed_by_matching_wait p profile initial a b pre e w constraints
    complete (coord p 0) thread counter issue completion completionIndex waitId waitIndex waitClock
    point record state issueHere rfl own actualPosition actualActive waitPosition waitHere
      (phase.trans (by rw [tile,selected]))

#print axioms source_copy_observed_by_consumer_wait
end HopperMatmulParam
