import Kernels.HopperMatmulParam.SourceCopyCompletionLowerBoundProof
import Kernels.HopperMatmulParam.SourceCopyKeyProof
import Kernels.HopperMatmulParam.SourceCopyBudgetProof
import Kernels.HopperMatmulParam.BarrierCompletionBudgetProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Proof metadata obtained from the actual complete producer execution.
This record is not a new CandidateConstraints or Pre field. -/
structure SourceCopyInventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness) where
  log : List SourceIteration
  trace : SourceIterationTrace p.slices 0 log
  actual : ∀ iteration∈log,SourceMapControlIteration p initial profile (coord p 0)
    (e.execution.oracle (coord p 0)) p.slices true iteration
  cta : sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
    [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
      log.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2)
  issues : bulkIssueEvents (e.execution.finalState (coord p 0)).events=
    (generationCopySiteLog p (coord p 0) p.slices log).map
      (SourceCopySite.event p (coord p 0))
  covers : ∀ completion record bytes,
    (w.graph e).mbarrier? completion=some record →
    record.operation=.update (.completeTx bytes) none →
    ∃ issue site,site∈generationCopySiteLog p (coord p 0) p.slices log ∧
      (w.graph e).bulkCompleteTxOf issue completion ∧
      (w.graph e).event? issue=some (site.event p (coord p 0)) ∧
      record.address=objectAddress p (coord p 0) (generationStage site.1) ∧
      bytes=roleTransferBytes site.2.1

theorem graph_source_copy_inventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0))) :
    Nonempty (SourceCopyInventory p profile initial e w) := by
  obtain ⟨log,trace,actual,cta,issues,covers⟩:=graph_complete_tx_from_source_inventory
    p profile initial a b pre e w constraints complete snapshot
  exact ⟨⟨log,trace,actual,cta,issues,covers⟩⟩

/-- Every actual completion before a real q-to-q+1 transition debits a copy
in one of that stage's first q+1 source generations. Phase monotonicity is
applied to the actual predecessor of the transition, not to a later state. -/
theorem source_completion_before_boundary_key
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (stage : Fin 2) (phase boundary : Nat) (previous : MBarrierCounts)
    (bound : boundary ≤ (w.mbarriers.history (stageObject stage)).length)
    (previousActive : (w.mbarriers.state (stageObject stage) (boundary-1)).active=some previous)
    (previousPhase : previous.primary=phase)
    (completion index bytes : Nat) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers (stageObject stage) index completion)
    (before : index < boundary)
    (found : (w.graph e).mbarrier? completion=some record)
    (operation : record.operation=.update (.completeTx bytes) none) :
    ∃ issue site,site∈generationCopySiteLog p (coord p 0) p.slices inventory.log ∧
      (w.graph e).bulkCompleteTxOf issue completion ∧
      (w.graph e).event? issue=some (site.event p (coord p 0)) ∧
      bytes=roleTransferBytes site.2.1 ∧
      (site.1,site.2.1)∈stageCopyKeys stage (phase+1) := by
  obtain ⟨issue,site,member,own,issueHere,address,count⟩:=
    inventory.covers completion record bytes found operation
  obtain ⟨entry,entryHere,layout,qualifiers⟩:=
    constraints.mbarriers.entries (stageObject stage) index completion position
  have entryEq:=Option.some.inj (entryHere.symm.trans found)
  subst entry
  have actualLayout : (w.graph e).layout record.address=
      some (stageObject (generationStage site.1)) := by
    rw [address]
    exact barrier_object_layout p initial (coord p 0) (generationStage site.1)
  have stageEq : generationStage site.1=stage :=
    stage_object_injective (Option.some.inj (actualLayout.symm.trans layout))
  have transition:=constraints.mbarriers.transition (stageObject stage)
    index completion record position found
  rw [operation] at transition
  obtain ⟨state,result,active,updated,nextActive⟩:=
    MBarrierLife.apply_update_data _ _ _ (.completeTx bytes) none transition
  obtain ⟨after,afterActive,monotone⟩:=ExecutionGraph.MBarrierProtocol.active_primary_ordered
    (w.graph e) w.mbarriers constraints.mbarriers
    (graph_mbarrier_no_invalidation p profile initial a b pre e w complete)
    (stageObject stage) index (boundary-1) (by omega) (by omega) state active
  have afterEq:=Option.some.inj (afterActive.symm.trans previousActive)
  subst after
  have sitePosition:=position
  have siteActive:=active
  rw [←stageEq] at sitePosition siteActive
  have lower:=source_copy_completion_phase_lower_bound p profile initial a b pre e w
    constraints admitted complete snapshot inventory.log inventory.trace inventory.actual
    inventory.cta site member issue completion index state issueHere own sitePosition siteActive
  refine ⟨issue,site,member,own,issueHere,count,?_⟩
  apply (stage_copy_key_mem stage (phase+1) site.1 site.2.1).mpr
  have parity:=congrArg Fin.val stageEq
  change site.1%2=stage.val at parity
  exact ⟨site.1/2,by omega,by omega⟩

#print axioms graph_source_copy_inventory
#print axioms source_completion_before_boundary_key
end HopperMatmulParam
