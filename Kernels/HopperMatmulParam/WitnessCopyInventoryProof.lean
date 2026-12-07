import Kernels.HopperMatmulParam.WitnessJoint
import Kernels.HopperMatmulParam.SourceBulkIssueGraphProof
import Kernels.HopperMatmulParam.SourceCopyInventoryProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Recover the actual source-copy inventory WITHOUT assuming consistency
or memory axioms. This breaks the dependency cycle when constructing RF/co. -/
theorem matrix_source_copy_inventory_exists
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) :
    Nonempty (SourceCopyInventory p profile initial (matrixObserved p profile initial a b pre) w) := by
  let e := matrixObserved p profile initial a b pre
  let g := w.graph e
  have complete := matrix_observed_complete p profile initial a b pre
  obtain ⟨snapshot,rest⟩ := complete_raw_execution p initial profile a b pre (coord p 0)
    (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)) (complete (coord p 0))
  obtain ⟨log,trace,actual,cta,issues,coversIssues⟩ :=
    graph_all_bulk_issues_in_source_inventory p profile initial a b pre e w complete snapshot
  refine ⟨{ log := log,trace := trace,actual := actual,cta := cta,issues := issues,covers := ?_ }⟩
  intro completion record bytes found operation
  obtain ⟨issue,owned⟩ := matrix_bulk_completion_provenance p profile initial a b pre w completion record bytes found operation
  have details := owned
  obtain ⟨point,issued,address,credit,control,issueFound,completionKind,effect,
    controlFound,addressEq,operationEq,semantics,scope⟩ := details
  have controlEq := Option.some.inj (controlFound.symm.trans found)
  subst control
  have creditEq : credit = bytes :=
    MBarrierCountUpdate.completeTx.inj (MBarrierOperation.update.inj (operationEq.symm.trans operation)).1
  obtain ⟨site,member,siteHere⟩ := coversIssues issue point issued address credit issueFound completionKind
  have sourceIssue : g.asyncIssue? issue = some
      (⟨(geometry p).threadId (coord p 0),site.2.2,0,0⟩,
        ⟨⟨(geometry p).threadId (coord p 0),site.2.2,0⟩,
          .mbarrier (objectAddress p (coord p 0) (generationStage site.1))
            (roleTransferBytes site.2.1)⟩) := by
    simp only [g,e,ExecutionGraph.asyncIssue?,siteHere,SourceCopySite.event,sourceCopyIssueAt]
  have recordEq := congrArg Prod.snd (Option.some.inj (issueFound.symm.trans sourceIssue))
  have completionEq : AsyncCompletion.mbarrier address credit =
      .mbarrier (objectAddress p (coord p 0) (generationStage site.1)) (roleTransferBytes site.2.1) :=
    completionKind.symm.trans (congrArg AsyncIssueRecord.completion recordEq)
  have fields := AsyncCompletion.mbarrier.inj completionEq
  exact ⟨issue,site,member,owned,siteHere,addressEq.trans fields.1,creditEq.symm.trans fields.2⟩

noncomputable def matrixCopyInventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) : SourceCopyInventory p profile initial (matrixObserved p profile initial a b pre) w :=
  Classical.choice (matrix_source_copy_inventory_exists p profile initial a b pre w)

#print axioms matrix_source_copy_inventory_exists
end HopperMatmulParam.Witness
