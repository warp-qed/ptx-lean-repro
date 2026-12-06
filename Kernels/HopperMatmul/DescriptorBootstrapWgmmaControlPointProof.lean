import Kernels.HopperMatmul.DescriptorBootstrapWgmmaControlTraceProof
import Common.PTX.WgmmaControlSourceRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem diagnosticControlPoint_clock_order (thread : ThreadCoord (geometry params)) (first last : Fin 5) :
    (diagnosticControlPoint thread first).instruction < (diagnosticControlPoint thread last).instruction ↔ first.val < last.val:=by
  fin_cases first <;> fin_cases last <;> simp [diagnosticControlPoint,diagnosticControlClock]

theorem diagnosticControlMatching_at_source (graph : ExecutionGraph SymbolicByte) (id : Nat)
    (thread : ThreadCoord (geometry params)) (site : Fin 5)
    (found : graph.wgmmaControl? id=some (diagnosticControlPoint thread site,diagnosticControlRecord site)) :
    (diagnosticControlMatching graph).generation id=site.val:=by
  fin_cases site <;> cases flag : producerFlag params thread <;>
    simp [diagnosticControlMatching,found,diagnosticControlPoint,diagnosticControlClock,diagnosticControlRecord,
      prefillSteps,flag]

theorem diagnosticThreadControlEvents_has_site (thread : ThreadCoord (geometry params))
    (event : Event SymbolicByte) (member : event∈diagnosticThreadControlEvents thread) :
    ∃ site : Fin 5,event=diagnosticControlEvent thread site:=by
  simp only [diagnosticThreadControlEvents,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩
  · exact ⟨4,rfl⟩

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- Exhaustive original-control source coverage, including their record PC,
kind, real program point and the preexisting matching generation. -/
theorem investigation_wgmma_control_data (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint)
    (record : WgmmaControlRecord) (found : (w.graph e).wgmmaControl? id=some (point,record)) :
    ∃ (thread : ThreadCoord (geometry params)) (site : Fin 5),
      point=diagnosticControlPoint thread site ∧ record=diagnosticControlRecord site ∧
      (diagnosticControlMatching (w.graph e)).generation id=site.val:=by
  let event : Event SymbolicByte:=⟨.program point,.wgmmaControl record⟩
  have here:=(w.graph e).event_of_wgmma_control id point record found
  have member : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point member rfl
  obtain ⟨thread,threadMember⟩:=(e.execution.event_mem event).mp raw
  have projected : event∈wgmmaControlEvents (e.execution.finalState thread).events:=
    (mem_wgmmaControlEvents _ event).mpr ⟨threadMember,record,rfl⟩
  rw [investigation_thread_wgmma_control_events profile initial a b pre answers two tail e same thread] at projected
  obtain ⟨site,eventEq⟩:=diagnosticThreadControlEvents_has_site thread event projected
  have pointEq : point=diagnosticControlPoint thread site:=EventOrigin.program.inj (congrArg Event.origin eventEq)
  have recordEq : record=diagnosticControlRecord site:=EventKind.wgmmaControl.inj (congrArg Event.kind eventEq)
  refine ⟨thread,site,pointEq,recordEq,?_⟩
  apply diagnosticControlMatching_at_source (w.graph e) id thread site
  simpa only [pointEq,recordEq] using found

/-- Every launched source thread really supplies every collective call. -/
theorem investigation_wgmma_control_exists (w : ConsistencyWitness) (thread : ThreadCoord (geometry params)) (site : Fin 5) :
    ∃ id,(w.graph e).wgmmaControl? id=some (diagnosticControlPoint thread site,diagnosticControlRecord site) ∧
      (diagnosticControlMatching (w.graph e)).generation id=site.val:=by
  have projected : diagnosticControlEvent thread site∈wgmmaControlEvents (e.execution.finalState thread).events:=by
    rw [investigation_thread_wgmma_control_events profile initial a b pre answers two tail e same thread]
    fin_cases site <;> simp [diagnosticThreadControlEvents]
  have inThread:=((mem_wgmmaControlEvents _ _).mp projected).1
  have raw : diagnosticControlEvent thread site∈e.execution.events:=
    (e.execution.event_mem _).mpr ⟨thread,inThread⟩
  have observed : diagnosticControlEvent thread site∈e.events:=by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
  have graphHere : (w.graph e).event? id=some (diagnosticControlEvent thread site):=here
  have found : (w.graph e).wgmmaControl? id=some (diagnosticControlPoint thread site,diagnosticControlRecord site):=by
    simp [ExecutionGraph.wgmmaControl?,graphHere,diagnosticControlEvent]
  exact ⟨id,found,diagnosticControlMatching_at_source (w.graph e) id thread site found⟩

theorem investigation_wgmma_control_unique (w : ConsistencyWitness) (first last : Nat)
    (point actual : ProgramPoint) (record other : WgmmaControlRecord)
    (left : (w.graph e).wgmmaControl? first=some (point,record))
    (right : (w.graph e).wgmmaControl? last=some (actual,other))
    (thread : point.thread=actual.thread)
    (generation : (diagnosticControlMatching (w.graph e)).generation first=
      (diagnosticControlMatching (w.graph e)).generation last) : first=last:=by
  obtain ⟨threadA,siteA,pointEq,recordEq,generationA⟩:=investigation_wgmma_control_data profile initial a b pre answers two tail e same
    w first point record left
  obtain ⟨threadB,siteB,actualEq,otherEq,generationB⟩:=investigation_wgmma_control_data profile initial a b pre answers two tail e same
    w last actual other right
  have threads : threadA=threadB:=(geometry params).threadId_injective (by
    simpa only [pointEq,actualEq,diagnosticControlPoint] using thread)
  have sites : siteA=siteB:=Fin.ext (generationA.symm.trans (generation.trans generationB))
  have points : point=actual:=by rw [pointEq,actualEq,threads,sites]
  have complete : e.execution.Complete:=by
    rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  have unique:=observed_program_points_unique params profile initial e complete w
  have firstEvent:=(w.graph e).event_of_wgmma_control first point record left
  have lastEvent:=(w.graph e).event_of_wgmma_control last actual other right
  apply unique first last point
  · simp [ExecutionGraph.programPoint,firstEvent,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,lastEvent,Event.programPoint,EventOrigin.programPoint,←points]

theorem investigation_wgmma_control_order (w : ConsistencyWitness) (first last : Nat)
    (point actual : ProgramPoint) (record other : WgmmaControlRecord)
    (left : (w.graph e).wgmmaControl? first=some (point,record))
    (right : (w.graph e).wgmmaControl? last=some (actual,other)) (before : (w.graph e).po first last) :
    (diagnosticControlMatching (w.graph e)).generation first < (diagnosticControlMatching (w.graph e)).generation last:=by
  obtain ⟨threadA,siteA,pointEq,recordEq,generationA⟩:=investigation_wgmma_control_data profile initial a b pre answers two tail e same
    w first point record left
  obtain ⟨threadB,siteB,actualEq,otherEq,generationB⟩:=investigation_wgmma_control_data profile initial a b pre answers two tail e same
    w last actual other right
  obtain ⟨p,q,ph,qh,ordered⟩:=before
  have firstEvent:=(w.graph e).event_of_wgmma_control first point record left
  have lastEvent:=(w.graph e).event_of_wgmma_control last actual other right
  have pp : (w.graph e).programPoint first=some point:=by
    simp [ExecutionGraph.programPoint,firstEvent,Event.programPoint,EventOrigin.programPoint]
  have qq : (w.graph e).programPoint last=some actual:=by
    simp [ExecutionGraph.programPoint,lastEvent,Event.programPoint,EventOrigin.programPoint]
  have peq : p=point:=Option.some.inj (ph.symm.trans pp)
  have qeq : q=actual:=Option.some.inj (qh.symm.trans qq)
  subst p
  subst q
  have threads : threadA=threadB:=(geometry params).threadId_injective (by
    simpa only [pointEq,actualEq,diagnosticControlPoint] using ordered.1)
  rw [generationA,generationB]
  rw [pointEq,actualEq,←threads] at ordered
  apply (diagnosticControlPoint_clock_order threadA siteA siteB).mp
  rcases ordered.2 with clock | ⟨equal,phase⟩
  · exact clock
  · change (0:Nat)<0 at phase
    omega
end Actual

#print axioms diagnosticControlPoint_clock_order
#print axioms diagnosticControlMatching_at_source
#print axioms diagnosticThreadControlEvents_has_site
#print axioms investigation_wgmma_control_data
#print axioms investigation_wgmma_control_exists
#print axioms investigation_wgmma_control_unique
#print axioms investigation_wgmma_control_order
end HopperMatmul.DescriptorBootstrap
