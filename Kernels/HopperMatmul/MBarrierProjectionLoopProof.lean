import Kernels.HopperMatmul.DescriptorBootstrapMBarrierPrefixProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem loop_ready_mbarrier_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    mbarrierEvents (loopReady p thread state).events=mbarrierEvents state.events:=by
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  simp [loopReady,MachineState.emitKinds,MachineState.advance,mbarrierEvents,Event.mbarrierOnly?,frame]

theorem poll_success_mbarrier_projection (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (state : MachineState) :
    mbarrierEvents (pollResult p thread counter true state).events=mbarrierEvents state.events++
      [successfulAcquireEvent p thread counter state.instruction]:=by
  simp [pollResult,waitResult,MachineState.advance,MachineState.write,mbarrierEvents,
    Event.mbarrierOnly?,successfulAcquireEvent,successfulAcquireRecord]

theorem computed_controls_mbarrier_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    mbarrierEvents (computedState p thread state).events=mbarrierEvents state.events:=by
  simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,MachineState.emitKinds,MachineState.advance,
    mbarrierEvents,Event.mbarrierOnly?]

theorem ComputeSnapshot.mbarrier_projection_single_poll {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState} (snapshot : ComputeSnapshot p thread O counter entry)
    (polls : snapshot.polls=2) :
    mbarrierEvents snapshot.final.events=mbarrierEvents entry.events++
      [successfulAcquireEvent p thread counter (stagePrefix counter entry 8).instruction]:=by
  have trace:=snapshot.trace
  rw [polls] at trace
  have waited:=DescriptorBootstrap.wait_trace_two_step_result trace
  have stage:=(stage_frame counter entry 8 (by decide)).2.2.2.2
  have input:=(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2
  change mbarrierEvents (computedState p thread snapshot.issued).events=_
  rw [computed_controls_mbarrier_projection,
    snapshot.data.mbarrier_projection _ _ (geometry p) thread (memory p) O snapshot.valid,
    input,waited,poll_success_mbarrier_projection,stage]

theorem iteration_mbarrier_projection_inactive {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p profile thread O index counter tripCount producer entry)
    (inactive : (refillFlag counter tripCount && producer)=false)
    (polls : snapshot.computed.polls=2) :
    mbarrierEvents snapshot.final.events=mbarrierEvents entry.events++
      [successfulAcquireEvent p thread counter (stagePrefix counter entry 8).instruction]:=by
  have refillEvents : snapshot.refilled.events=snapshot.computed.final.events:=by
    have data:=snapshot.refillData
    rcases data with ⟨active,first,second,firstEq,da,db⟩ | ⟨disabled,finalEq⟩
    · rw [inactive] at active;cases active
    · rw [finalEq]
      cases flag : refillFlag counter tripCount <;> cases producer <;>
        simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
          refillCompare,refillAdd,flag,MachineState.advance,MachineState.write]
  have finalEvents : snapshot.final.events=snapshot.refilled.events:=by
    cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write]
  rw [finalEvents,refillEvents]
  exact snapshot.computed.mbarrier_projection_single_poll polls

theorem StoreTrace.mbarrier_projection {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    mbarrierEvents final.events=mbarrierEvents entry.events:=by
  induction trace with
  | empty=>rfl
  | @write count state tail bound access valid ih=>
    have projected : mbarrierEvents (RealMemory.writeResult (geometry p) thread state access).events=
        mbarrierEvents state.events:=by
      simp [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance,mbarrierEvents,Event.mbarrierOnly?]
    exact projected.trans ih

theorem exit_mbarrier_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    mbarrierEvents (exitState p thread state).events=mbarrierEvents state.events:=by
  simp [exitState,MachineState.advance,mbarrierEvents,Event.mbarrierOnly?]

#print axioms loop_ready_mbarrier_projection
#print axioms poll_success_mbarrier_projection
#print axioms computed_controls_mbarrier_projection
#print axioms ComputeSnapshot.mbarrier_projection_single_poll
#print axioms iteration_mbarrier_projection_inactive
#print axioms StoreTrace.mbarrier_projection
#print axioms exit_mbarrier_projection
end HopperMatmul
