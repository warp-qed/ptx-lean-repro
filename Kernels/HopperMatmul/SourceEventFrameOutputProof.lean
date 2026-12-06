import Kernels.HopperMatmul.SourceEventFrameLoopProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_event_frame_write_result (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (access : MemoryAccess SymbolicByte) (property : SourceEventFrameState state) :
    SourceEventFrameState (RealMemory.writeResult (geometry p) thread state access):=by
  intro event member
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · rw [List.mem_singleton.mp fresh];simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant]

theorem StoreTrace.event_frame {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    SourceEventFrameState entry → SourceEventFrameState final:=by
  induction trace with
  | empty=>intro property;exact property
  | write tail bound access valid ih=>intro property;exact source_event_frame_write_result p thread _ access (ih property)

theorem source_event_frame_exit (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : SourceEventFrameState state) :
    SourceEventFrameState (exitState p thread state):=by
  intro event member
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · rw [List.mem_singleton.mp fresh];simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant]

theorem RawExecutionSnapshot.event_frame {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p profile thread O steps)
    (complete : (runState p profile thread O steps).status=.exited) :
    SourceEventFrameState snapshot.output.final:=by
  have parameters:=complete_parameter_source_event_frame p profile thread O steps complete 4 (by decide)
  have entry:=source_event_frame_prefill_entry p thread _ parameters
  have prefilled:=source_event_frame_prefill snapshot.entry.prefillData entry
  have ready:=source_event_frame_loop_ready p thread _ prefilled
  have loop:=snapshot.loopTrace.event_frame ready
  have address:=source_event_frame_of_events_equal snapshot.loopFinal
    (outputPrefix (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9)
    (output_frame (threadWord p thread) snapshot.entry.output snapshot.loopFinal 9 (by decide)).2.2.2.2 loop
  have written:=snapshot.output.trace.event_frame address
  exact source_event_frame_exit p thread snapshot.output.written written

theorem complete_thread_source_event_frame (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    SourceEventFrameState (runState p profile thread O steps):=by
  obtain ⟨snapshot,_⟩:=complete_raw_execution p profile thread O steps complete
  rw [snapshot.completedRun]
  exact snapshot.event_frame complete

theorem observed_source_event_frame (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete) :
    ∀ event∈e.events,SourceEventFrame event:=by
  intro event member
  simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at member
  rcases member with ((start | raw) | finish) | observer
  · rw [start];simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant,asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor]
  · obtain ⟨thread,here⟩:=(e.execution.event_mem event).mp raw
    exact complete_thread_source_event_frame p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      (complete thread) event here
  · rw [finish];simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant,asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor]
  · obtain ⟨site,siteHere,equal⟩:=List.mem_map.mp observer
    rw [←equal];simp [observerEvent,SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant,asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor]

#print axioms source_event_frame_write_result
#print axioms StoreTrace.event_frame
#print axioms source_event_frame_exit
#print axioms RawExecutionSnapshot.event_frame
#print axioms complete_thread_source_event_frame
#print axioms observed_source_event_frame
end HopperMatmul
