import Kernels.HopperMatmulParam.SourceCtaPairingProof
import Common.Proof.Execution.Collectives.WgmmaObservedEventRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_cta_arrival_some_data (event : Event SymbolicByte) (point : ProgramPoint)
    (use : BarrierUse) (projected : sourceCta? false event=some (point,use)) :
    event=⟨.program point,.barrierArrive use⟩ := by
  cases event with
  | mk origin kind=>
    cases origin <;> cases kind <;> simp_all [sourceCta?]

theorem source_cta_return_some_data (event : Event SymbolicByte) (point : ProgramPoint)
    (use : BarrierUse) (projected : sourceCta? true event=some (point,use)) :
    ∃ actual : ProgramPoint,event=⟨.program actual,.barrierReturn use⟩ ∧
      ⟨actual.thread,actual.instruction,0,0⟩=point := by
  cases event with
  | mk origin kind=>
    cases origin with
    | program actual=>
      cases kind <;> try cases projected
      exact ⟨actual,rfl,rfl⟩
    | asynchronous thread instruction agent slot=>cases projected
    | observer launch address=>cases projected
    | boundary launch=>cases projected

theorem source_cta_point_has_graph_arrival
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) (use : BarrierUse)
    (member : (point,use)∈sourceCtaPoints false (e.execution.finalState thread).events) :
    ∃ id,(w.graph e).barrierArrival? id=some (point,use) := by
  obtain ⟨event,inThread,projected⟩:=List.mem_filterMap.mp member
  have eventEq:=source_cta_arrival_some_data event point use projected
  have raw : event∈e.execution.events := (e.execution.event_mem event).mpr ⟨thread,inThread⟩
  have observed : event∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
  refine ⟨id,?_⟩
  have graphHere : (w.graph e).event? id=some event := here
  simp [ExecutionGraph.barrierArrival?,graphHere,eventEq,Event.barrierArrival?]

theorem source_cta_point_has_graph_return
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) (use : BarrierUse)
    (member : (point,use)∈sourceCtaPoints true (e.execution.finalState thread).events) :
    ∃ id actual,(w.graph e).barrierReturn? id=some (actual,use) ∧
      ⟨actual.thread,actual.instruction,0,0⟩=point := by
  obtain ⟨event,inThread,projected⟩:=List.mem_filterMap.mp member
  obtain ⟨actual,eventEq,normalized⟩:=source_cta_return_some_data event point use projected
  have raw : event∈e.execution.events := (e.execution.event_mem event).mpr ⟨thread,inThread⟩
  have observed : event∈e.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
    exact Or.inl (Or.inl (Or.inr raw))
  obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
  refine ⟨id,actual,?_,normalized⟩
  have graphHere : (w.graph e).event? id=some event := here
  simp [ExecutionGraph.barrierReturn?,graphHere,eventEq,Event.barrierReturn?]

theorem graph_cta_arrival_in_source_thread
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : (w.graph e).barrierArrival? id=some (point,use)) :
    ∃ thread : ThreadCoord (geometry p),
      point.thread=(geometry p).threadId thread ∧
      (point,use)∈sourceCtaPoints false (e.execution.finalState thread).events := by
  obtain ⟨event,here,origin,kind⟩:=(w.graph e).arrival_info id point use found
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw:=observed_program_event_in_execution e event point observed origin
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  have projected : (point,use)∈sourceCtaPoints false (e.execution.finalState thread).events :=
    List.mem_filterMap.mpr ⟨event,member,by simp [sourceCta?,origin,kind]⟩
  have emitter:=(complete_source_cta_metadata p profile initial matrixA matrixB pre thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread) false point use projected).1
  exact ⟨thread,emitter,projected⟩

theorem graph_cta_arrival_in_given_source_thread
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : (w.graph e).barrierArrival? id=some (point,use))
    (emitter : point.thread=(geometry p).threadId thread) :
    (point,use)∈sourceCtaPoints false (e.execution.finalState thread).events := by
  obtain ⟨actual,actualEmitter,member⟩:=
    graph_cta_arrival_in_source_thread p profile initial matrixA matrixB pre e w complete id point use found
  have same : actual=thread:=(geometry p).threadId_injective (actualEmitter.symm.trans emitter)
  simpa only [same] using member

#print axioms source_cta_arrival_some_data
#print axioms source_cta_return_some_data
#print axioms source_cta_point_has_graph_arrival
#print axioms source_cta_point_has_graph_return
#print axioms graph_cta_arrival_in_source_thread
#print axioms graph_cta_arrival_in_given_source_thread
end HopperMatmulParam
