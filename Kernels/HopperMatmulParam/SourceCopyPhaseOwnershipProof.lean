import Kernels.HopperMatmulParam.SourceCompletedBudgetCoverageProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Once the actual source reaches the completed phase required by tile g,
that tile's own completion belongs to phase floor(g/2). This is derived from
the actual prefix budget and source identities, not an enrollment axiom. -/
theorem source_copy_completion_phase_of_completed_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (issue completion completionIndex : Nat) (completionState : MBarrierCounts)
    (issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0)))
    (own : (w.graph e).bulkCompleteTxOf issue completion)
    (completionPosition : ExecutionGraph.mbarrierPosition w.mbarriers
      (stageObject (generationStage site.1)) completionIndex completion)
    (completionActive : (w.mbarriers.state (stageObject (generationStage site.1))
      completionIndex).active=some completionState)
    (reachedIndex : Nat) (reachedState : MBarrierCounts)
    (reachedBound : reachedIndex ≤ (w.mbarriers.history (stageObject (generationStage site.1))).length)
    (reachedActive : (w.mbarriers.state (stageObject (generationStage site.1))
      reachedIndex).active=some reachedState)
    (reachedPhase : reachedState.primary=site.1/2+1) :
    completionState.primary=site.1/2 := by
  obtain ⟨boundary,state,limit,active,number,pending,transactions,
    previous,positive,previousActive,previousPhase⟩:=
    graph_completed_primary_boundary p profile initial a b pre e w constraints complete
      (stageObject (generationStage site.1)) (site.1/2) reachedIndex reachedBound
      reachedState reachedActive (by omega)
  have bound : boundary ≤ (w.mbarriers.history (stageObject (generationStage site.1))).length := by omega
  have keyMember : (site.1,site.2.1)∈stageCopyKeys (generationStage site.1) (site.1/2+1) := by
    apply (stage_copy_key_mem _ _ _ _).mpr
    refine ⟨site.1/2,by omega,?_⟩
    change site.1=2*(site.1/2)+site.1%2
    omega
  obtain ⟨credited,entry,inPrefix,keyEq⟩:=source_completed_budget_covers_keys
    p profile initial a b pre e w constraints admitted complete snapshot inventory
      (generationStage site.1) (site.1/2) boundary bound state previous active number
      pending transactions previousActive previousPhase _ keyMember
  have sameSite:=source_copy_site_eq_of_key p (coord p 0) p.slices inventory.log
    inventory.trace pre.atLeastTwoSlices (pre_slice_bound p initial a b pre)
    entry.site site entry.member member keyEq
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩
  have targetPoint : (w.graph e).programPoint issue=some point :=
    (w.graph e).program_point_of_event issue _ point issueEvent rfl
  have creditedEvent : (w.graph e).event? entry.issue=some (site.event p (coord p 0)) := by
    rw [←sameSite]
    exact entry.issueEvent
  have creditedPoint : (w.graph e).programPoint entry.issue=some point :=
    (w.graph e).program_point_of_event entry.issue _ point creditedEvent rfl
  have sameIssue:=constraints.programPoints entry.issue issue point creditedPoint targetPoint
  have creditedOwn:=entry.own
  rw [sameIssue] at creditedOwn
  have sameCompletion:=constraints.bulkCompletion.unique issue credited completion creditedOwn own
  obtain ⟨index,before,position,creditPositive⟩:=completed_prefix_event_position
    (w.graph e) w.mbarriers (stageObject (generationStage site.1)) boundary credited inPrefix
  have sameIndex : completionIndex=index :=
    (constraints.mbarriers.uniqueHistory (stageObject (generationStage site.1))).eq_of_getElem?_eq
      (List.getElem?_eq_some_iff.mp completionPosition).1
      (by rw [completionPosition,position,sameCompletion])
  have beforeBoundary : completionIndex ≤ boundary-1 := by omega
  obtain ⟨after,afterActive,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial a b pre e w complete)
    (stageObject (generationStage site.1)) completionIndex (boundary-1)
    beforeBoundary (by omega) completionState completionActive
  have sameState:=Option.some.inj (afterActive.symm.trans previousActive)
  subst after
  have lower:=source_copy_completion_phase_lower_bound p profile initial a b pre e w
    constraints admitted complete snapshot inventory.log inventory.trace inventory.actual inventory.cta
    site member issue completion completionIndex completionState issueEvent own
    completionPosition completionActive
  omega

#print axioms source_copy_completion_phase_of_completed_phase
end HopperMatmulParam
