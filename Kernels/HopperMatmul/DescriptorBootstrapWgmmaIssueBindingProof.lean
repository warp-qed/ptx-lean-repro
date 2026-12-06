import Kernels.HopperMatmul.DescriptorBootstrapWgmmaSourceDataProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

theorem investigation_wgmma_half_form (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩)) : record.format.isHalf=true:=by
  obtain ⟨thread,stage,pointEq,layout,generation⟩:=investigation_wgmma_layout_data profile initial a b pre answers two tail e same
    w id point n record found
  rw [layout.2.2.1]
  rfl

/-- Every actual WGMMA operation has its OWN actual emitted asynchronous
issue, bound by the original identity and group completion domain. -/
theorem investigation_wgmma_actual_async_issue (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩)) :
    ∃ issue,(w.graph e).wgmmaAsyncIssueOf id issue:=by
  obtain ⟨thread,state,next,data,pointEq,recordEq,valid,subset⟩:=
    investigation_wgmma_source_data profile initial a b pre answers two tail e same w id point n record found
  have member:=subset (data.actual_async_issue_mem state next (geometry params) thread (memory params)
    (e.execution.oracle thread) valid)
  obtain ⟨issue,here⟩:=List.mem_iff_getElem?.mp member
  have graphHere : (w.graph e).event? issue=some (MachineState.WgmmaData.issue state (geometry params) thread):=here
  have issueHere : (w.graph e).asyncIssue? issue=some
      (⟨(geometry params).threadId thread,state.instruction,1,0⟩,
       ⟨⟨(geometry params).threadId thread,state.instruction,0⟩,.group .wgmma⟩):=by
    simp [ExecutionGraph.asyncIssue?,graphHere,MachineState.WgmmaData.issue]
  refine ⟨issue,point,n,record,_,_,found,issueHere,?_,?_,?_,rfl⟩
  all_goals simp only [pointEq]
end Actual

#print axioms investigation_wgmma_half_form
#print axioms investigation_wgmma_actual_async_issue
end HopperMatmul.DescriptorBootstrap
