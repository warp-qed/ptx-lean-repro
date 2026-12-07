import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Kernels.HopperMatmulParam.SourceBulkIssueGraphProof
import Kernels.HopperMatmulParam.BarrierTransactionBalanceProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every actual transaction debit belongs to one of the source's actual
tagged A/B copies and has exactly that role's byte count and stage object.
There are no extra control events available to complete a missing copy. -/
theorem graph_complete_tx_from_source_inventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0))) :
    ∃ log : List SourceIteration,
      SourceIterationTrace p.slices 0 log ∧
      (∀ iteration∈log,SourceMapControlIteration p initial profile (coord p 0)
        (e.execution.oracle (coord p 0)) p.slices true iteration) ∧
      (sourceCtaPoints false (e.execution.finalState (coord p 0)).events=
        [sourceCtaPoint p (coord p 0) (firstBarrierSteps p (coord p 0)+1)]++
          log.map (fun iteration=>sourceCtaPoint p (coord p 0) iteration.2)) ∧
      (bulkIssueEvents (e.execution.finalState (coord p 0)).events=
        (generationCopySiteLog p (coord p 0) p.slices log).map
          (SourceCopySite.event p (coord p 0))) ∧
      ∀ completion record bytes,
        (w.graph e).mbarrier? completion=some record →
        record.operation=.update (.completeTx bytes) none →
        ∃ issue site,site∈generationCopySiteLog p (coord p 0) p.slices log ∧
          (w.graph e).bulkCompleteTxOf issue completion ∧
          (w.graph e).event? issue=some (site.event p (coord p 0)) ∧
          record.address=objectAddress p (coord p 0) (generationStage site.1) ∧
          bytes=roleTransferBytes site.2.1 := by
  obtain ⟨log,trace,actual,cta,inventory,covers⟩:=graph_all_bulk_issues_in_source_inventory
    p profile initial a b pre e w complete snapshot
  refine ⟨log,trace,actual,cta,inventory,?_⟩
  intro completion record bytes found operation
  obtain ⟨event,here,kind,asyncOrigin⟩:=graph_complete_tx_has_async_origin
    p profile initial a b pre e w complete completion record bytes found operation
  obtain ⟨issue,own⟩:=constraints.bulkCompletion.provenance
    completion event record bytes here asyncOrigin kind operation
  have ownership:=own
  obtain ⟨point,issueRecord,address,count,control,issueHere,completionKind,
    effect,controlHere,controlAddress,controlOperation,release,scope⟩:=ownership
  obtain ⟨site,siteMember,issueEvent⟩:=covers issue point issueRecord address count
    issueHere completionKind
  have sourceHere : (w.graph e).asyncIssue? issue=some
      (⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩,
        ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
          .mbarrier (objectAddress p (coord p 0) (generationStage site.1))
            (roleTransferBytes site.2.1)⟩) := by
    simp only [ExecutionGraph.asyncIssue?,issueEvent,SourceCopySite.event,sourceCopyIssueAt]
  have pair:=Option.some.inj (issueHere.symm.trans sourceHere)
  cases pair
  cases completionKind
  have controlEq:=Option.some.inj (controlHere.symm.trans found)
  subst control
  have countEq : roleTransferBytes site.2.1=bytes :=
    MBarrierCountUpdate.completeTx.inj
      (MBarrierOperation.update.inj (controlOperation.symm.trans operation)).1
  exact ⟨issue,site,siteMember,own,issueEvent,controlAddress,countEq.symm⟩

#print axioms graph_complete_tx_from_source_inventory

/-- For this source's strictly positive A/B byte weights, a subset cannot
have the full expected transaction budget while omitting a copy. Actual
history/source proofs must supply the subset and exact budget; neither is a
new execution constraint or a numerical Pre assumption. -/
theorem source_copy_budget_saturation
    (included expected : Finset (Nat×Fin 2))
    (subset : included⊆expected)
    (budget : (∑ site∈included,roleTransferBytes site.2)=
      ∑ site∈expected,roleTransferBytes site.2) : included=expected := by
  apply Finset.ext
  intro site
  constructor
  · exact fun member=>subset member
  · intro member
    by_contra missing
    have positive : 0<roleTransferBytes site.2 := by
      rcases site with ⟨tile,role⟩
      fin_cases role <;> simp [roleTransferBytes]
    have less:=Finset.sum_lt_sum_of_subset subset member missing positive
      (fun other _ _=>Nat.zero_le (roleTransferBytes other.2))
    rw [budget] at less
    exact (Nat.lt_irrefl _) less

#print axioms source_copy_budget_saturation

end HopperMatmulParam
