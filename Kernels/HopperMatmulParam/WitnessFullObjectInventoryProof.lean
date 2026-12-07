import Kernels.HopperMatmulParam.WitnessMatrixObjectLogProof
import Kernels.HopperMatmulParam.WitnessOriginalPrefillObjectProof
import Kernels.HopperMatmulParam.WitnessOriginalObjectIterationProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

def matrixEntryObjectEvents (p : Params) (thread : ThreadCoord (geometry p)) :
    List (Event SymbolicByte) :=
  if producerFlag p thread then
    initialObjectEvents p thread (fixedEntry p thread)++
      canonicalPrefillObjectEvents p thread (prefillEntry p thread (fixedEntry p thread)).instruction
  else []

theorem matrix_entry_original_object_events
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    objectEvents (matrixThreadLoop p profile initial a b pre thread).entry.events=
      matrixEntryObjectEvents p thread := by
  let e:=matrixObserved p profile initial a b pre
  let chosen:=matrixThreadLoop p profile initial a b pre thread
  obtain ⟨snapshot,_⟩:=complete_entry p initial profile a b pre thread
    (matrixOracle p initial a b thread) (e.execution.steps thread)
      (matrix_observed_complete p profile initial a b pre thread)
  have fixed:=actual_fixed_entry p profile initial a b pre thread (matrixOracle p initial a b thread)
  change runState p profile initial thread (matrixOracle p initial a b thread) 4=fixedEntry p thread at fixed
  have data:=snapshot.prefillData
  rw [fixed] at data
  have prefill:=original_prefill_object_events p initial a b pre thread
    (matrixOracle p initial a b thread) _ _ data (prefill_entry_descriptor_registers p thread)
  have readyEq : chosen.entry=loopReady p thread snapshot.prefill :=
    chosen.entryRun.symm.trans snapshot.readyRun
  have eventEq:=congrArg (fun state : MachineState=>objectEvents state.events) readyEq
  exact eventEq.trans (by
    rw [object_events_loop_ready,prefill,object_events_prefill_entry,object_events_fixed_entry,List.nil_append]
    cases flag : producerFlag p thread <;> simp [matrixEntryObjectEvents,flag])

theorem matrix_full_object_inventory
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    ∃ log : List ObjectIteration,
      SourceIterationTrace p.slices 0 (log.map (fun item=>(item.counter,item.clock))) ∧
      log.length=p.slices.toNat ∧
      (∀ item∈log,ObjectIterationSource p initial profile thread
        (matrixOracle p initial a b thread) p.slices (producerFlag p thread) item) ∧
      objectEvents ((matrixObserved p profile initial a b pre).execution.finalState thread).events=
        matrixEntryObjectEvents p thread++log.flatMap (fun item=>item.events p thread) := by
  obtain ⟨log,tests,size,actual,events⟩:=matrix_source_object_log p profile initial a b pre thread
  exact ⟨log,tests,size,actual,by
    rw [events,matrix_entry_original_object_events p profile initial a b pre thread]⟩

#print axioms matrix_entry_original_object_events
#print axioms matrix_full_object_inventory
end HopperMatmulParam.Witness
