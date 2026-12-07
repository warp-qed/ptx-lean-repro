import Kernels.HopperMatmulParam.SourceCopyPhaseAcquireProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Recover a real copy's own complete-tx endpoint, valid object-history
position and exact source phase, all on the same candidate/witness. -/
theorem source_copy_own_history
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (inventory : SourceCopyInventory p profile initial e w)
    (site : SourceCopySite) (member : site∈generationCopySiteLog p (coord p 0) p.slices inventory.log)
    (issue : Nat) (issueEvent : (w.graph e).event? issue=some (site.event p (coord p 0))) :
    ∃ (completion index : Nat) (state : MBarrierCounts),
      (w.graph e).bulkCompleteTxOf issue completion ∧
      ExecutionGraph.mbarrierPosition w.mbarriers (stageObject (generationStage site.1)) index completion ∧
      (w.mbarriers.state (stageObject (generationStage site.1)) index).active=some state ∧
      state.primary=site.1/2 := by
  let point : ProgramPoint:=⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩
  let record : AsyncIssueRecord:=
    ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
      .mbarrier (objectAddress p (coord p 0) (generationStage site.1))
        (roleTransferBytes site.2.1)⟩
  have issueHere : (w.graph e).asyncIssue? issue=some (point,record) := by
    simp only [ExecutionGraph.asyncIssue?,issueEvent,SourceCopySite.event,sourceCopyIssueAt,point,record]
  obtain ⟨completion,own⟩:=constraints.bulkCompletion.present issue point record
    (objectAddress p (coord p 0) (generationStage site.1)) (roleTransferBytes site.2.1) issueHere rfl
  have ownership:=own
  obtain ⟨actualPoint,actualRecord,address,bytes,control,actualHere,kind,effect,
    controlHere,controlAddress,operation,release,scope⟩:=ownership
  have pair:=Option.some.inj (actualHere.symm.trans issueHere)
  cases pair
  cases kind
  obtain ⟨object,index,layout,position⟩:=constraints.mbarriers.covers completion control controlHere
  have actualLayout : (w.graph e).layout control.address=
      some (stageObject (generationStage site.1)) := by
    rw [controlAddress]
    exact barrier_object_layout p initial (coord p 0) (generationStage site.1)
  have objectEq:=Option.some.inj (layout.symm.trans actualLayout)
  subst object
  have transition:=constraints.mbarriers.transition (stageObject (generationStage site.1))
    index completion control position controlHere
  rw [operation] at transition
  obtain ⟨state,result,active,updated,nextActive⟩:=MBarrierLife.apply_update_data _ _ _
    (.completeTx (roleTransferBytes site.2.1)) none transition
  exact ⟨completion,index,state,own,position,active,
    source_copy_completion_phase p profile initial a b pre e w constraints admitted complete
      snapshot inventory site member issue completion index state issueEvent own position active⟩

#print axioms source_copy_own_history
end HopperMatmulParam
