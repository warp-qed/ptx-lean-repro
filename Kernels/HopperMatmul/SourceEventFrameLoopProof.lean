import Kernels.HopperMatmul.SourceEventFrameEntryProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_event_frame_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (property : SourceEventFrameState state) :
    SourceEventFrameState (pollResult p thread counter success state):=by
  intro event member
  by_cases old : event∈state.events
  · exact property event old
  cases success <;> simp [pollResult,waitResult,MachineState.advance,MachineState.write,old] at member
  all_goals (rw [member];simp [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant,asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor])

theorem WaitTrace.event_frame {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    SourceEventFrameState entry → SourceEventFrameState final:=by
  induction trace with
  | success state answer=>intro property;exact source_event_frame_poll p thread counter true state property
  | retry state count final answer tail ih=>intro property;exact ih (source_event_frame_poll p thread counter false state property)

theorem source_event_frame_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (property : SourceEventFrameState issued) :
    SourceEventFrameState (computedState p thread issued):=by
  intro event member
  by_cases old : event∈issued.events
  · exact property event old
  simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
    MachineState.emitKinds,MachineState.advance,old] at member
  simp_all [SourceEventFrame,SourceUnusedProtocolKindsAbsent,Event.ownershipOK,Event.memory?,EventOrigin.participant,asyncProxyFence,AsyncFenceSpace.domain,ProxyFence.supportedFor] <;> aesop

theorem ComputeSnapshot.event_frame {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState} (snapshot : ComputeSnapshot p thread O counter entry)
    (property : SourceEventFrameState entry) : SourceEventFrameState snapshot.final:=by
  have stage:=source_event_frame_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 property
  have waited:=snapshot.trace.event_frame stage
  have input:=source_event_frame_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waited
  have issued:=source_event_frame_after_multiply p thread O _ _ snapshot.data input snapshot.valid
  exact source_event_frame_computed_controls p thread snapshot.issued issued

theorem source_event_frame_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (property : SourceEventFrameState state) :
    SourceEventFrameState (refillDispatch counter tripCount producer state):=by
  apply source_event_frame_of_events_equal state _ _ property
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem source_event_frame_refill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p thread O counter tripCount producer entry final)
    (property : SourceEventFrameState entry) : SourceEventFrameState final:=by
  have dispatched:=source_event_frame_refill_dispatch counter tripCount producer entry property
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstMeta : SourceEventFrameState first:=by
      rw [firstEq];exact source_event_frame_expect p thread (stageIndex counter) _ dispatched
    have secondMeta:=source_event_frame_after_tma p thread O _ _ _ firstMeta dataA.evaluation
    exact source_event_frame_after_tma p thread O _ _ _ secondMeta dataB.evaluation
  · rw [finalEq];exact dispatched

theorem IterationSnapshot.event_frame {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p profile thread O index counter tripCount producer entry)
    (property : SourceEventFrameState entry) : SourceEventFrameState snapshot.final:=by
  have computed:=snapshot.computed.event_frame property
  have refilled:=source_event_frame_refill snapshot.refillData computed
  apply source_event_frame_of_events_equal snapshot.refilled _ _ refilled
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,MachineState.advance,MachineState.write]

theorem LoopTrace.event_frame {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p profile thread O tripCount producer index counter entry count final) :
    SourceEventFrameState entry → SourceEventFrameState final:=by
  induction trace with
  | finish snapshot exit=>intro property;exact snapshot.event_frame property
  | advance snapshot again tail ih=>intro property;exact ih (snapshot.event_frame property)

#print axioms source_event_frame_poll
#print axioms WaitTrace.event_frame
#print axioms source_event_frame_computed_controls
#print axioms ComputeSnapshot.event_frame
#print axioms source_event_frame_refill_dispatch
#print axioms source_event_frame_refill
#print axioms IterationSnapshot.event_frame
#print axioms LoopTrace.event_frame
end HopperMatmul
