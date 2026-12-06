import Kernels.HopperMatmul.SourceEventFrameBaseProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_event_frame_parameter_result (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot)
    (property : SourceEventFrameState state) :
    SourceEventFrameState (parameterResult p thread state slot value encoded size):=by
  intro event member
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · rw [List.mem_singleton.mp fresh]
    simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant,asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor]

theorem complete_parameter_source_event_frame (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → SourceEventFrameState (runState p profile thread O count):=by
  intro count bound
  induction count with
  | zero=>exact source_event_frame_initial p thread
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq]
    exact source_event_frame_parameter_result p thread _ slot value encoded size (ih (by omega))

theorem source_event_frame_prefill_entry (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : SourceEventFrameState state) :
    SourceEventFrameState (prefillEntry p thread state):=by
  intro event member
  by_cases old : event∈state.events
  · exact property event old
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
      afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,old,
      MachineState.emitKinds,MachineState.write,MachineState.advance] at member
  all_goals (simp_all [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant,asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor] <;> aesop)

theorem source_event_frame_expect (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2)
    (state : MachineState) (property : SourceEventFrameState state) :
    SourceEventFrameState (expectResult p thread stage state):=by
  intro event member
  change event∈state.events++[_] at member
  rcases List.mem_append.mp member with old | fresh
  · exact property event old
  · rw [List.mem_singleton.mp fresh]
    simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant,asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor]

theorem source_event_frame_prefill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {entry final : MachineState} (data : PrefillData p thread O entry final)
    (property : SourceEventFrameState entry) : SourceEventFrameState final:=by
  rcases data with ⟨flag,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨flag,equal⟩
  · have a0Meta:=source_event_frame_after_tma p thread O _ _ _
      (source_event_frame_expect p thread 0 entry property) da0.evaluation
    have b0Meta:=source_event_frame_after_tma p thread O _ _ _ a0Meta db0.evaluation
    have a1Meta:=source_event_frame_after_tma p thread O _ _ _
      (source_event_frame_expect p thread 1 b0 b0Meta) da1.evaluation
    exact source_event_frame_after_tma p thread O _ _ _ a1Meta db1.evaluation
  · rw [equal];exact property

theorem source_event_frame_loop_ready (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (property : SourceEventFrameState state) :
    SourceEventFrameState (loopReady p thread state):=by
  intro event member
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  simp [loopReady,MachineState.emitKinds,MachineState.advance,frame] at member
  rcases member with old | fresh
  · exact property event old
  · rw [fresh]
    simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant,asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor]

#print axioms source_event_frame_parameter_result
#print axioms complete_parameter_source_event_frame
#print axioms source_event_frame_prefill_entry
#print axioms source_event_frame_expect
#print axioms source_event_frame_prefill
#print axioms source_event_frame_loop_ready
end HopperMatmul
