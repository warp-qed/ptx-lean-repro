import Kernels.HopperMatmulParam.SourceCopyInventoryProof
import Kernels.HopperMatmulParam.BarrierCompletionPrefixProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- A label recovered from one actual completion, with its own actual issue.
These fields are proved from the emitted event and bulk provenance. -/
structure SourceCompletionEntry
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    (inventory : SourceCopyInventory p profile initial e w) (completion : Nat) where
  issue : Nat
  site : SourceCopySite
  member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log
  own : (w.graph e).bulkCompleteTxOf issue completion
  issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0))
  record : MBarrierRecord
  found : (w.graph e).mbarrier? completion=some record
  operation : record.operation=.update (.completeTx (roleTransferBytes site.2.1)) none
  address : record.address=objectAddress p (coord p 0) (generationStage site.1)
  bytes : barrierCompletionBytes (w.graph e) completion=roleTransferBytes site.2.1

theorem source_completion_entry_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (inventory : SourceCopyInventory p profile initial e w)
    (completion : Nat) (positive : 0 < barrierCompletionBytes (w.graph e) completion) :
    Nonempty (SourceCompletionEntry inventory completion) := by
  cases found : (w.graph e).mbarrier? completion with
  | none=>simp [barrierCompletionBytes,found] at positive
  | some record=>
    rcases graph_mbarrier_record_shape p profile initial a b pre e w complete completion record found with
      ⟨thread,point,here,shape⟩ | completionShape
    · cases shape <;> simp [barrierCompletionBytes,found] at positive
    · obtain ⟨bytes,operation,semantics,scope⟩:=completionShape
      obtain ⟨issue,site,member,own,issueEvent,address,count⟩:=
        inventory.covers completion record bytes found operation
      refine ⟨⟨issue,site,member,own,issueEvent,record,found,?_,address,?_⟩⟩
      · simpa only [count] using operation
      · simp [barrierCompletionBytes,found,operation,count]

/-- Equal tile/role labels identify the same source issue and therefore the
same completion by the original bulk uniqueness rule. No duplicate credit
can contribute twice to a completed-phase budget. -/
theorem source_completion_entry_key_injective
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (inventory : SourceCopyInventory p profile initial e w)
    (first last : Nat) (left : SourceCompletionEntry inventory first)
    (right : SourceCompletionEntry inventory last)
    (equal : (left.site.1,left.site.2.1)=(right.site.1,right.site.2.1)) : first=last := by
  have sameSite:=source_copy_site_eq_of_key p (coord p 0) p.slices inventory.log
    inventory.trace pre.atLeastTwoSlices (pre_slice_bound p initial a b pre)
    left.site right.site left.member right.member equal
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),left.site.2.2,0,0⟩
  have leftPoint : (w.graph e).programPoint left.issue=some point :=
    (w.graph e).program_point_of_event left.issue _ point left.issueEvent rfl
  have rightEvent : (w.graph e).event? right.issue=some (left.site.event p (coord p 0)) := by
    rw [sameSite]
    exact right.issueEvent
  have rightPoint : (w.graph e).programPoint right.issue=some point :=
    (w.graph e).program_point_of_event right.issue _ point rightEvent rfl
  have sameIssue:=constraints.programPoints left.issue right.issue point leftPoint rightPoint
  have rightOwn:=right.own
  rw [←sameIssue] at rightOwn
  exact constraints.bulkCompletion.unique left.issue first last left.own rightOwn

theorem SourceCompletionEntry.before_boundary_key
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel p profile initial)} {w : ConsistencyWitness}
    {inventory : SourceCopyInventory p profile initial e w} {completion : Nat}
    (entry : SourceCompletionEntry inventory completion)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (stage : Fin 2) (phase boundary : Nat) (previous : MBarrierCounts)
    (bound : boundary ≤ (w.mbarriers.history (stageObject stage)).length)
    (previousActive : (w.mbarriers.state (stageObject stage) (boundary-1)).active=some previous)
    (previousPhase : previous.primary=phase)
    (index : Nat)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers (stageObject stage) index completion)
    (before : index < boundary) :
    (entry.site.1,entry.site.2.1)∈stageCopyKeys stage (phase+1) := by
  obtain ⟨record,found,layout,qualifiers⟩:=
    constraints.mbarriers.entries (stageObject stage) index completion position
  have equal:=Option.some.inj (found.symm.trans entry.found)
  subst record
  have actualLayout : (w.graph e).layout entry.record.address=
      some (stageObject (generationStage entry.site.1)) := by
    rw [entry.address]
    exact barrier_object_layout p initial (coord p 0) (generationStage entry.site.1)
  have stageEq : generationStage entry.site.1=stage :=
    stage_object_injective (Option.some.inj (actualLayout.symm.trans layout))
  have transition:=constraints.mbarriers.transition (stageObject stage)
    index completion entry.record position entry.found
  rw [entry.operation] at transition
  obtain ⟨state,result,active,updated,nextActive⟩:=
    MBarrierLife.apply_update_data _ _ _ (.completeTx (roleTransferBytes entry.site.2.1)) none transition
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
    inventory.cta entry.site entry.member entry.issue completion index state
    entry.issueEvent entry.own sitePosition siteActive
  apply (stage_copy_key_mem stage (phase+1) entry.site.1 entry.site.2.1).mpr
  have parity:=congrArg Fin.val stageEq
  change entry.site.1%2=stage.val at parity
  exact ⟨entry.site.1/2,by omega,by omega⟩

#print axioms source_completion_entry_exists
#print axioms source_completion_entry_key_injective
#print axioms SourceCompletionEntry.before_boundary_key
end HopperMatmulParam
