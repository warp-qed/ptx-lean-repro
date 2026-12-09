import Kernels.HopperMatmulParam.SourceWgmmaClockProof
import Common.Proof.Execution.Collectives.WgmmaObservedEventRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_wgmma_point_some_data (event : Event SymbolicByte) (point : ProgramPoint)
    (projected : sourceWgmmaPoint? event=some point) :
    ∃ (n : WgmmaN) (record : WgmmaIssueRecord n),event=⟨.program point,.wgmmaIssue n record⟩ := by
  cases event with
  | mk origin kind=>
    cases origin with
    | program actualPoint=>
      cases kind <;> try cases projected
      rename_i n record
      exact ⟨n,record,rfl⟩
    | asynchronous thread instruction agent slot=>cases projected
    | observer launch address=>cases projected
    | boundary launch=>cases projected

theorem source_wgmma_point_has_graph_issue
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint)
    (member : point∈sourceWgmmaPoints (e.execution.finalState thread).events) :
    ∃ (id : Nat) (n : WgmmaN) (record : WgmmaIssueRecord n),
      (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩) := by
  obtain ⟨event,inThread,projected⟩:=List.mem_filterMap.mp member
  obtain ⟨n,record,eventEq⟩:=source_wgmma_point_some_data event point projected
  have raw : event∈e.execution.events := (e.execution.event_mem event).mpr ⟨thread,inThread⟩
  have observed : event∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
  refine ⟨id,n,record,?_⟩
  have graphHere : (w.graph e).event? id=some event := here
  simp [ExecutionGraph.wgmmaIssue?,graphHere,eventEq]

/-- Every actual issue is in its emitting thread's exact source projection.
Boundary and observer events cannot supply extra collective iterations. -/
theorem graph_wgmma_point_in_source_thread
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (id : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩)) :
    ∃ thread : ThreadCoord (geometry p),
      point.thread=(geometry p).threadId thread ∧
      point∈sourceWgmmaPoints (e.execution.finalState thread).events := by
  let event : Event SymbolicByte:=⟨.program point,.wgmmaIssue n record⟩
  have eventHere:=(w.graph e).event_of_wgmma_issue id point n record found
  have observed : event∈e.events := List.mem_iff_getElem?.mpr ⟨id,eventHere⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  have projected : point∈sourceWgmmaPoints (e.execution.finalState thread).events :=
    List.mem_filterMap.mpr ⟨event,member,rfl⟩
  have emitter:=(complete_source_wgmma_point_emitter p profile initial matrixA matrixB pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) point projected).1
  exact ⟨thread,emitter,projected⟩

theorem graph_wgmma_point_in_given_source_thread
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (id : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩))
    (emitter : point.thread=(geometry p).threadId thread) :
    point∈sourceWgmmaPoints (e.execution.finalState thread).events := by
  obtain ⟨actual,actualEmitter,member⟩:=
    graph_wgmma_point_in_source_thread p profile initial matrixA matrixB pre e w complete id point n record found
  have sameThread : actual=thread := (geometry p).threadId_injective (actualEmitter.symm.trans emitter)
  simpa only [sameThread] using member

#print axioms source_wgmma_point_some_data
#print axioms source_wgmma_point_has_graph_issue
#print axioms graph_wgmma_point_in_source_thread
#print axioms graph_wgmma_point_in_given_source_thread
end HopperMatmulParam
