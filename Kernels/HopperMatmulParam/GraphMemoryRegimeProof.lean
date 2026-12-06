import Kernels.HopperMatmulParam.MemoryRegimeProof
import Kernels.HopperMatmulParam.InputReadonlyProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem graph_operation_regime (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (id : Nat) (operation : MemoryOperation SymbolicByte)
    (found : (w.graph e).memory? id=some operation) :
    OperationRegime p initial operation ∨
      (∃ site∈e.domain.sites,operation=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
        (w.graph e).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))):=by
  rcases graph_memory_cases p profile initial e w id operation found with
    ⟨thread,event,inThread,eventHere,memoryHere⟩ | ⟨site,inDomain,rfl,eventHere⟩
  · obtain ⟨snapshot,_⟩:=complete_raw_execution p initial profile a b pre thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)
    have member : event∈snapshot.output.final.events:=by
      change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events at inThread
      simpa only [snapshot.completedRun] using inThread
    exact Or.inl (snapshot.memory_regime a b pre event operation member memoryHere)
  · exact Or.inr ⟨site,inDomain,rfl,eventHere⟩

#print axioms graph_operation_regime
end HopperMatmulParam
