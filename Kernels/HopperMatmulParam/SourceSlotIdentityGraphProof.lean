import Kernels.HopperMatmulParam.SourceSlotIdentityOutputProof
import Common.Proof.Execution.Collectives.AsyncOriginGraphRules
import Common.PTX.MemoryModel.ComponentConsistency
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768
/-- Unique asynchronous effect slots for every actual completed execution
of this source, including its real TMA and WGMMA operand events. -/
theorem graph_source_unique_async_origins (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).uniqueAsyncOrigins:=by
  exact observed_unique_async_origins e
    (fun thread=>complete_thread_source_slot_identity p profile initial a b pre thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)) w.rf w.co w.sc
#print axioms graph_source_unique_async_origins
end HopperMatmulParam
