import Kernels.HopperMatmul.SourceAsyncMetadataLoopProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_metadata_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (property : SourceAsyncMetadataState state) :
    SourceAsyncMetadataState (RealMemory.writeResult (geometry p) thread state access):=by
  intro event member
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · rw [List.mem_singleton.mp fresh];trivial

theorem StoreTrace.async_metadata {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    SourceAsyncMetadataState entry → SourceAsyncMetadataState final:=by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>intro property;exact source_metadata_write_result p thread _ access (ih property)

theorem source_metadata_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : SourceAsyncMetadataState state) :
    SourceAsyncMetadataState (exitState p thread state):=by
  intro event member
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · rw [List.mem_singleton.mp fresh];trivial

theorem RawExecutionSnapshot.async_metadata {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    SourceAsyncMetadataState snapshot.output.final:=by
  have parameters:=complete_parameter_source_metadata p profile thread O steps complete 4 (by decide)
  have entry:=source_metadata_prefill_entry p thread _ parameters
  have prefilled:=source_metadata_prefill snapshot.entry.prefillData entry
  have ready:=source_metadata_loop_ready p thread _ prefilled
  have loop:=snapshot.loopTrace.async_metadata ready
  have address:=source_metadata_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loop
  have written:=snapshot.output.trace.async_metadata address
  exact source_metadata_exit p thread snapshot.output.written written

theorem complete_thread_source_metadata (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    SourceAsyncMetadataState (runState p profile thread O steps):=by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.async_metadata complete

theorem observed_source_async_metadata (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete) :
    ∀ event∈e.events,SourceAsyncMetadata event:=by
  intro event member
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observer
  · rw [start];trivial
  · obtain ⟨thread,here⟩:=(e.execution.event_mem event).mp raw
    exact complete_thread_source_metadata p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (complete thread) event here
  · rw [finish];trivial
  · obtain ⟨site,siteHere,equal⟩:=List.mem_map.mp observer
    rw [←equal];trivial

#print axioms source_metadata_write_result
#print axioms StoreTrace.async_metadata
#print axioms source_metadata_exit
#print axioms RawExecutionSnapshot.async_metadata
#print axioms complete_thread_source_metadata
#print axioms observed_source_async_metadata
end HopperMatmul
