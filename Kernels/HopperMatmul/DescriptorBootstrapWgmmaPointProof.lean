import Kernels.HopperMatmul.DescriptorBootstrapWgmmaTraceProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem diagnosticWgmmaMatching_at_point (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (thread : ThreadCoord (geometry params)) (stage : Fin 2)
    (here : graph.programPoint id=some (diagnosticWgmmaPoint thread stage)) :
    (diagnosticWgmmaMatching graph).generation id=stage.val:=by
  fin_cases stage <;> cases flag : producerFlag params thread <;>
    simp [diagnosticWgmmaMatching,here,diagnosticWgmmaPoint,diagnosticWgmmaClock,prefillSteps,flag]

theorem diagnosticWgmmaPoint_clock_order (thread : ThreadCoord (geometry params)) (first last : Fin 2) :
    (diagnosticWgmmaPoint thread first).instruction < (diagnosticWgmmaPoint thread last).instruction ↔ first.val < last.val:=by
  fin_cases first <;> fin_cases last <;> simp [diagnosticWgmmaPoint,diagnosticWgmmaClock]

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- Every actual WGMMA operation belongs to one of the two real source
iterations, with the SAME preexisting generation function. -/
theorem investigation_wgmma_point_data (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? id=some (point,⟨n,record⟩)) :
    ∃ (thread : ThreadCoord (geometry params)) (stage : Fin 2),
      point=diagnosticWgmmaPoint thread stage ∧
      (diagnosticWgmmaMatching (w.graph e)).generation id=stage.val:=by
  have complete : e.execution.Complete:=by
    rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  obtain ⟨thread,owner,member⟩:=graph_wgmma_point_in_source_thread params profile initial e w complete id point n record found
  rw [investigation_thread_wgmma_points profile initial a b pre answers two tail e same thread] at member
  have actual:=(w.graph e).event_of_wgmma_issue id point n record found
  have programHere : (w.graph e).programPoint id=some point:=by
    simp [ExecutionGraph.programPoint,actual,Event.programPoint,EventOrigin.programPoint]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact ⟨thread,0,rfl,diagnosticWgmmaMatching_at_point (w.graph e) id thread 0 programHere⟩
  · exact ⟨thread,1,rfl,diagnosticWgmmaMatching_at_point (w.graph e) id thread 1 programHere⟩

/-- A real graph operation exists for every launched lane and each of the
two actual source iterations. No collective or numerical law is assumed. -/
theorem investigation_wgmma_point_exists (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry params)) (stage : Fin 2) :
    ∃ (id : Nat) (n : WgmmaN) (record : WgmmaIssueRecord n),
      (w.graph e).wgmmaIssue? id=some (diagnosticWgmmaPoint thread stage,⟨n,record⟩) ∧
      (diagnosticWgmmaMatching (w.graph e)).generation id=stage.val:=by
  have member : diagnosticWgmmaPoint thread stage∈sourceWgmmaPoints (e.execution.finalState thread).events:=by
    rw [investigation_thread_wgmma_points profile initial a b pre answers two tail e same thread]
    fin_cases stage <;> simp
  obtain ⟨id,n,record,found⟩:=source_wgmma_point_has_graph_issue params profile initial e w thread _ member
  have actual:=(w.graph e).event_of_wgmma_issue id _ n record found
  have programHere : (w.graph e).programPoint id=some (diagnosticWgmmaPoint thread stage):=by
    simp [ExecutionGraph.programPoint,actual,Event.programPoint,EventOrigin.programPoint]
  exact ⟨id,n,record,found,diagnosticWgmmaMatching_at_point (w.graph e) id thread stage programHere⟩

theorem investigation_wgmma_generation_unique (w : ConsistencyWitness) (first last : Nat)
    (point actual : ProgramPoint) (n m : WgmmaN) (record : WgmmaIssueRecord n) (other : WgmmaIssueRecord m)
    (left : (w.graph e).wgmmaIssue? first=some (point,⟨n,record⟩))
    (right : (w.graph e).wgmmaIssue? last=some (actual,⟨m,other⟩))
    (thread : point.thread=actual.thread)
    (generation : (diagnosticWgmmaMatching (w.graph e)).generation first=
      (diagnosticWgmmaMatching (w.graph e)).generation last) : first=last:=by
  obtain ⟨threadA,stageA,pointEq,generationA⟩:=investigation_wgmma_point_data profile initial a b pre answers two tail e same
    w first point n record left
  obtain ⟨threadB,stageB,actualEq,generationB⟩:=investigation_wgmma_point_data profile initial a b pre answers two tail e same
    w last actual m other right
  have threads : threadA=threadB:=(geometry params).threadId_injective (by
    simpa only [pointEq,actualEq,diagnosticWgmmaPoint] using thread)
  have stages : stageA=stageB:=Fin.ext (generationA.symm.trans (generation.trans generationB))
  have points : point=actual:=by rw [pointEq,actualEq,threads,stages]
  have complete : e.execution.Complete:=by
    rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  have unique:=observed_program_points_unique params profile initial e complete w
  have firstEvent:=(w.graph e).event_of_wgmma_issue first point n record left
  have lastEvent:=(w.graph e).event_of_wgmma_issue last actual m other right
  apply unique first last point
  · simp [ExecutionGraph.programPoint,firstEvent,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,lastEvent,Event.programPoint,EventOrigin.programPoint,←points]

theorem investigation_wgmma_generation_order (w : ConsistencyWitness) (first last : Nat)
    (point actual : ProgramPoint) (n m : WgmmaN) (record : WgmmaIssueRecord n) (other : WgmmaIssueRecord m)
    (left : (w.graph e).wgmmaIssue? first=some (point,⟨n,record⟩))
    (right : (w.graph e).wgmmaIssue? last=some (actual,⟨m,other⟩)) (before : (w.graph e).po first last) :
    (diagnosticWgmmaMatching (w.graph e)).generation first < (diagnosticWgmmaMatching (w.graph e)).generation last:=by
  obtain ⟨threadA,stageA,pointEq,generationA⟩:=investigation_wgmma_point_data profile initial a b pre answers two tail e same
    w first point n record left
  obtain ⟨threadB,stageB,actualEq,generationB⟩:=investigation_wgmma_point_data profile initial a b pre answers two tail e same
    w last actual m other right
  obtain ⟨p,q,ph,qh,ordered⟩:=before
  have firstEvent:=(w.graph e).event_of_wgmma_issue first point n record left
  have lastEvent:=(w.graph e).event_of_wgmma_issue last actual m other right
  have pp : (w.graph e).programPoint first=some point:=by
    simp [ExecutionGraph.programPoint,firstEvent,Event.programPoint,EventOrigin.programPoint]
  have qq : (w.graph e).programPoint last=some actual:=by
    simp [ExecutionGraph.programPoint,lastEvent,Event.programPoint,EventOrigin.programPoint]
  have peq : p=point:=Option.some.inj (ph.symm.trans pp)
  have qeq : q=actual:=Option.some.inj (qh.symm.trans qq)
  subst p
  subst q
  have threads : threadA=threadB:=(geometry params).threadId_injective (by
    simpa only [pointEq,actualEq,diagnosticWgmmaPoint] using ordered.1)
  rw [generationA,generationB]
  rw [pointEq,actualEq,←threads] at ordered
  apply (diagnosticWgmmaPoint_clock_order threadA stageA stageB).mp
  rcases ordered.2 with clock | ⟨equal,phase⟩
  · exact clock
  · change (0:Nat)<0 at phase
    omega
end Actual

#print axioms diagnosticWgmmaMatching_at_point
#print axioms diagnosticWgmmaPoint_clock_order
#print axioms investigation_wgmma_point_data
#print axioms investigation_wgmma_point_exists
#print axioms investigation_wgmma_generation_unique
#print axioms investigation_wgmma_generation_order
end HopperMatmul.DescriptorBootstrap
