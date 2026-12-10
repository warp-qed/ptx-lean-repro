import Kernels.HopperMatmulParam.EventOwnershipOutputProof
import Kernels.HopperMatmulParam.SourceCtaInventoryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem graph_event_ownership
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) : (w.graph e).eventOwnership := by
  intro id event here operation memoryHere
  have found : (w.graph e).memory? id=some operation := by
    simp only [ExecutionGraph.memory?,here,Option.bind_some,memoryHere]
  rcases graph_memory_cases p profile initial e w id operation found with
    ⟨thread,actual,inThread,eventHere,actualMemory⟩ | ⟨site,inDomain,rfl,observerHere⟩
  · have same:=Option.some.inj (eventHere.symm.trans here)
    subst actual
    obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
    have member : event∈snapshot.output.final.events := by
      change event∈(runState p profile initial thread (e.execution.oracle thread)
        (e.execution.steps thread)).events at inThread
      simpa only [snapshot.completedRun] using inThread
    exact snapshot.event_ownership a b pre event operation member actualMemory
  · have same:=Option.some.inj (here.symm.trans observerHere)
    rw [same]
    rfl

theorem graph_full_barrier_arrivals
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : (w.graph e).barrierArrival? id=some (point,use)) : use.validCount := by
  obtain ⟨inventory⟩:=source_cta_inventory p profile initial a b pre e w complete
  obtain ⟨t,i,pointEq,useEq⟩:=inventory.arrivals id point use found
  rw [useEq]
  trivial

theorem graph_full_barrier_returns
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (id : Nat) (point : ProgramPoint) (use : BarrierUse)
    (found : (w.graph e).barrierReturn? id=some (point,use)) : use.validCount := by
  obtain ⟨inventory⟩:=source_cta_inventory p profile initial a b pre e w complete
  obtain ⟨t,i,pointEq,slot,phase,useEq⟩:=inventory.returns id point use found
  rw [useEq]
  trivial

#print axioms graph_event_ownership
#print axioms graph_full_barrier_arrivals
#print axioms graph_full_barrier_returns
end HopperMatmulParam
