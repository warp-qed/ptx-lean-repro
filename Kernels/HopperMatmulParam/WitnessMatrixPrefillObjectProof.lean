import Kernels.HopperMatmulParam.WitnessMatrixObjectLogProof
import Kernels.HopperMatmulParam.WitnessPrefillObjectProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- The named witness's actual entry contributes the actual two initializers
on the producer and its actual four-copy prefill, rather than an assumed
initial opaque state. All later phases start from these real source events. -/
theorem matrix_prefill_object_log
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    ∃ prefill added,
      PrefillObjectLog p initial thread (matrixOracle p initial a b thread)
        (prefillEntry p thread (fixedEntry p thread)) prefill added ∧
      objectEvents (matrixThreadLoop p profile initial a b pre thread).entry.events=
        (if producerFlag p thread then initialObjectEvents p thread (fixedEntry p thread) else [])++added := by
  let e:=matrixObserved p profile initial a b pre
  let chosen:=matrixThreadLoop p profile initial a b pre thread
  have complete:=matrix_observed_complete p profile initial a b pre
  obtain ⟨snapshot,_⟩:=complete_entry p initial profile a b pre thread
    (matrixOracle p initial a b thread) (e.execution.steps thread) (complete thread)
  have fixed:=actual_fixed_entry p profile initial a b pre thread (matrixOracle p initial a b thread)
  have data:=snapshot.prefillData
  change runState p profile initial thread (matrixOracle p initial a b thread) 4=fixedEntry p thread at fixed
  rw [fixed] at data
  obtain ⟨added,log,events⟩:=prefill_object_log_exists data
  have readyEq : chosen.entry=loopReady p thread snapshot.prefill :=
    chosen.entryRun.symm.trans snapshot.readyRun
  refine ⟨snapshot.prefill,added,log,?_⟩
  have eventEq:=congrArg (fun state : MachineState=>objectEvents state.events) readyEq
  exact eventEq.trans (by
    rw [object_events_loop_ready,events,object_events_prefill_entry,object_events_fixed_entry,List.nil_append])

#print axioms matrix_prefill_object_log
end HopperMatmulParam.Witness
