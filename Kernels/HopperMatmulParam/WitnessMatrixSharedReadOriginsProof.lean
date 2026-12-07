import Kernels.HopperMatmulParam.WitnessLoopSharedReadOriginsProof
import Kernels.HopperMatmulParam.WitnessMatrixInitialOrSharedProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section
variable {g : ExecutionGraph SymbolicByte}
theorem store_trace_shared_read_origins
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    StateSharedReadOrigins p initial g entry → StateSharedReadOrigins p initial g final := by
  induction trace with
  | empty => intro property;exact property
  | @write count state tail bound output valid ih =>
    intro property event operation access member memoryHere selected byte value physical allocation
    change event∈state.events++[_] at member
    rcases List.mem_append.mp member with old | fresh
    · exact ih property event operation access old memoryHere selected byte value physical allocation
    · have same := List.mem_singleton.mp fresh
      subst event
      cases memoryHere
      cases selected

theorem exit_shared_read_origins
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateSharedReadOrigins p initial g state) :
    StateSharedReadOrigins p initial g (exitState p thread state) := by
  intro event operation access member memoryHere selected byte value physical allocation
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical allocation
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere

theorem output_snapshot_shared_read_origins
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {tid : BitVec 32} {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry : MachineState}
    (snapshot : OutputSnapshot p initial thread tid pointer values entry)
    (property : StateSharedReadOrigins p initial g entry) :
    StateSharedReadOrigins p initial g snapshot.final := by
  have prefixed := shared_read_origins_of_events_equal p initial entry
    (outputPrefix tid pointer entry 9) (output_frame tid pointer entry 9 (by decide)).2.2.2.2 property
  exact exit_shared_read_origins p initial thread snapshot.written (store_trace_shared_read_origins snapshot.trace prefixed)


end
theorem matrix_execution_shared_read_origins
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p)) :
    StateSharedReadOrigins p initial (w.graph (matrixObserved p profile initial a b pre)) ((matrixExecution p profile initial a b pre).finalState thread) := by
  let O := matrixOracle p initial a b thread
  obtain ⟨entry,count,final,reached,executed,trace,pc,running,threadIndex,base,registers,tailAnswers⟩ :=
    matrix_source_to_output_with_transfer_facts p profile initial a b pre thread (fun _=>.scalar (.bits 32 0))
  obtain ⟨source,rest⟩ := complete_entry p initial profile a b pre thread O
    ((matrixExecution p profile initial a b pre).steps thread)
    (matrix_execution_complete p profile initial a b pre thread)
  have entryEq : entry=source.ready := reached.symm.trans source.readyRun
  have entryReads : StateSharedReadOrigins p initial (w.graph (matrixObserved p profile initial a b pre)) entry := by
    rw [entryEq]
    exact nonshared_reads_shared_read_origins p initial source.ready
      (matrix_entry_ready_nonshared_reads p profile initial a b pre thread source)
  have entryPC : entry.pc=24 := by rw [entryEq];exact source.readyPC
  have entryRunning : entry.status=.running := by rw [entryEq];exact source.readyRunning
  have loopReads := copy_annotated_loop_shared_read_origins p profile initial a b pre
    (matrixObserved p profile initial a b pre) w (kernel_admitted p profile initial)
    (matrix_observed_complete p profile initial a b pre) thread
    (matrixAnswers p initial a b thread) (producerFlag p thread) trace entryPC entryRunning entryReads
  obtain ⟨output,exitedRun,exited,query⟩ := original_output_exists p profile initial a b pre thread O
    final (prefillSteps p thread+6+count) ((matrixAnswers p initial a b thread).result (p.slices.toNat-1))
    executed pc running threadIndex base registers
  have builtExit : (runState p profile initial thread O (prefillSteps p thread+6+count+14)).status=.exited := by
    rw [exitedRun]
    exact exited
  have same := exited_run_state_unique p profile initial thread O
    ((matrixExecution p profile initial a b pre).steps thread) (prefillSteps p thread+6+count+14)
    (matrix_execution_complete p profile initial a b pre thread) builtExit
  have finalEq : (matrixExecution p profile initial a b pre).finalState thread=output.final := same.trans exitedRun
  rw [finalEq]
  exact output_snapshot_shared_read_origins output loopReads


#print axioms matrix_execution_shared_read_origins
end HopperMatmulParam.Witness
