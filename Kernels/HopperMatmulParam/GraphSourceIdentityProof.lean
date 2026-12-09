import Kernels.HopperMatmulParam.SourceSlotIdentityGraphProof
import Common.Proof.Execution.Trace.SourceIdentityGraphRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

theorem graph_source_unique_program_points
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).uniqueProgramPoints := by
  exact observed_unique_program_points e
    (fun thread=>(complete_thread_source_slot_identity p profile initial a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread)).1.1) w.rf w.co w.sc

theorem graph_source_async_identity_rules
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) : (w.graph e).AsyncIdentityRules := by
  exact observed_async_identity_rules e
    (fun thread=>(complete_thread_source_slot_identity p profile initial a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread)).1) w.rf w.co w.sc

#print axioms graph_source_unique_program_points
#print axioms graph_source_async_identity_rules
end HopperMatmulParam
