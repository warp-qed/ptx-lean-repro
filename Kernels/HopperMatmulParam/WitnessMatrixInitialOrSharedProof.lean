import Kernels.HopperMatmulParam.WitnessSourceTransferFactsProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem store_trace_initial_or_shared
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    StateInitialOrSharedReads p initial entry → StateInitialOrSharedReads p initial final := by
  induction trace with
  | empty => intro property;exact property
  | @write count state tail bound output valid ih =>
    intro property event operation access member memoryHere selected byte value physical
    change event∈state.events++[_] at member
    rcases List.mem_append.mp member with old | fresh
    · exact ih property event operation access old memoryHere selected byte value physical
    · have same := List.mem_singleton.mp fresh
      subst event
      cases memoryHere
      cases selected

theorem exit_initial_or_shared
    (p : Params) (initial : InitialMemory) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : StateInitialOrSharedReads p initial state) :
    StateInitialOrSharedReads p initial (exitState p thread state) := by
  intro event operation access member memoryHere selected byte value physical
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event operation access old memoryHere selected byte value physical
  · have same := List.mem_singleton.mp fresh
    subst event
    cases memoryHere

theorem output_snapshot_initial_or_shared
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {tid : BitVec 32} {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry : MachineState}
    (snapshot : OutputSnapshot p initial thread tid pointer values entry)
    (property : StateInitialOrSharedReads p initial entry) :
    StateInitialOrSharedReads p initial snapshot.final := by
  have prefixed := initial_or_shared_of_events_equal p initial entry
    (outputPrefix tid pointer entry 9) (output_frame tid pointer entry 9 (by decide)).2.2.2.2 property
  exact exit_initial_or_shared p initial thread snapshot.written (store_trace_initial_or_shared snapshot.trace prefixed)

/-- Two completed prefixes of the SAME ordinary Oracle have the same
final interpreter state. The existing run_after_exit rule supplies stutter. -/
theorem exited_run_state_unique
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (first last : Nat)
    (firstExit : (runState p profile initial thread O first).status=.exited)
    (lastExit : (runState p profile initial thread O last).status=.exited) :
    runState p profile initial thread O first=runState p profile initial thread O last := by
  rcases le_total first last with before | reverse
  · have stable := MachineState.run_after_exit program (geometry p) thread profile (memory p initial) O
      first (last-first) firstExit
    change runState p profile initial thread O (first+(last-first))=runState p profile initial thread O first at stable
    rw [Nat.add_sub_of_le before] at stable
    exact stable.symm
  · have stable := MachineState.run_after_exit program (geometry p) thread profile (memory p initial) O
      last (first-last) lastExit
    change runState p profile initial thread O (last+(first-last))=runState p profile initial thread O last at stable
    rw [Nat.add_sub_of_le reverse] at stable
    exact stable

/-- On the already-named actual candidate, EVERY source read outside shared
allocation6 has its actual initial byte. No full memory witness is assumed. -/
theorem matrix_execution_initial_or_shared
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) :
    StateInitialOrSharedReads p initial ((matrixExecution p profile initial a b pre).finalState thread) := by
  let O := matrixOracle p initial a b thread
  obtain ⟨entry,count,final,reached,executed,trace,pc,running,threadIndex,base,registers,tailAnswers⟩ :=
    matrix_source_to_output_with_transfer_facts p profile initial a b pre thread (fun _=>.scalar (.bits 32 0))
  obtain ⟨source,rest⟩ := complete_entry p initial profile a b pre thread O
    ((matrixExecution p profile initial a b pre).steps thread)
    (matrix_execution_complete p profile initial a b pre thread)
  have entryEq : entry=source.ready := reached.symm.trans source.readyRun
  have entryReads : StateInitialOrSharedReads p initial entry := by
    rw [entryEq]
    exact initial_reads_initial_or_shared p initial source.ready
      (matrix_entry_ready_initial_reads p profile initial a b pre thread source)
  have loopReads := copy_annotated_loop_initial_or_shared p profile initial a b pre thread O
    (matrixAnswers p initial a b thread) (producerFlag p thread) trace entryReads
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
  exact output_snapshot_initial_or_shared output loopReads

#print axioms exited_run_state_unique
#print axioms matrix_execution_initial_or_shared
end HopperMatmulParam.Witness
