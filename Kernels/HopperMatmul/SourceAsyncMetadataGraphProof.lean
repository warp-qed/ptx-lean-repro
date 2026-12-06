import Common.PTX.AsyncIssueIncomingRules
import Kernels.HopperMatmul.SourceAsyncMetadataOutputProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem event_of_source_async_wait (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (point : ProgramPoint) (wait : AsyncWait) (found : graph.asyncWait? id=some (point,wait)) :
    graph.event? id=some ⟨.program point,.asyncWait wait⟩:=by
  unfold ExecutionGraph.asyncWait? at found
  cases here : graph.event? id with
  | none=>simp [here] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases origin <;> cases kind <;> simp_all

theorem graph_source_async_issue_metadata (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete) (w : ConsistencyWitness)
    (id : Nat) (point : ProgramPoint) (record : AsyncIssueRecord)
    (found : (w.graph e).asyncIssue? id=some (point,record)) :
    point.phase=0 ∧ record.completion≠.group .copy:=by
  have here:=(w.graph e).event_of_async_issue id point record found
  have member : (⟨.program point,.asyncIssue record⟩:Event SymbolicByte)∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  exact observed_source_async_metadata p profile initial e complete _ member

theorem graph_source_commit_metadata (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete) (w : ConsistencyWitness)
    (id : Nat) (family : AsyncFamily) (found : (w.graph e).isCommit id family) :
    ∃ point,(w.graph e).programPoint id=some point ∧ point.phase=1 ∧ family=.wgmma:=by
  obtain ⟨event,point,here,origin,kind⟩:=found
  have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have metadata:=observed_source_async_metadata p profile initial e complete event member
  have facts : point.phase=1 ∧ family=.wgmma:=by simpa only [SourceAsyncMetadata,origin,kind] using metadata
  refine ⟨point,?_,facts.1,facts.2⟩
  simp [ExecutionGraph.programPoint,here,Event.programPoint,origin,EventOrigin.programPoint]

theorem graph_source_wait_metadata (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete) (w : ConsistencyWitness)
    (id : Nat) (point : ProgramPoint) (wait : AsyncWait)
    (found : (w.graph e).asyncWait? id=some (point,wait)) :
    (w.graph e).programPoint id=some point ∧ point.phase=1 ∧ wait.family=.wgmma:=by
  have here:=event_of_source_async_wait (w.graph e) id point wait found
  have member : (⟨.program point,.asyncWait wait⟩:Event SymbolicByte)∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have metadata:=observed_source_async_metadata p profile initial e complete _ member
  refine ⟨?_,metadata⟩
  simp [ExecutionGraph.programPoint,here,Event.programPoint,EventOrigin.programPoint]

/-- No actual Hopper source issue belongs to cp.async's ordinary copy
family. This excludes only that BC alternative for this actual source. -/
theorem graph_source_no_copy_read_write_order (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete) (w : ConsistencyWitness)
    (first last : Nat) : ¬(w.graph e).copyReadWriteOrder first last:=by
  rintro ⟨issue,point,record,readOperation,writeOperation,here,family,rest⟩
  exact (graph_source_async_issue_metadata p profile initial e complete w issue point record here).2 family

#print axioms graph_source_async_issue_metadata
#print axioms graph_source_commit_metadata
#print axioms graph_source_wait_metadata
#print axioms graph_source_no_copy_read_write_order
end HopperMatmul
