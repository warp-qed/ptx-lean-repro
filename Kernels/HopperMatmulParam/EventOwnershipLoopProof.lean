import Kernels.HopperMatmulParam.EventOwnershipEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem event_ownership_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (signature : StateEventOwnership state) :
    StateEventOwnership (pollResult p thread counter success state) := by
  intro event operation member eventMemory
  have old : event∈state.events := by
    cases success <;> simp [pollResult,waitResult,MachineState.advance,MachineState.write] at member
    all_goals aesop (add simp Event.memory?)
  exact signature event operation old eventMemory

theorem WaitTrace.event_ownership {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    StateEventOwnership entry → StateEventOwnership final := by
  induction trace with
  | success state answer=>intro signature;exact event_ownership_poll p thread counter true state signature
  | retry state count final answer tail ih=>
    intro signature
    exact ih (event_ownership_poll p thread counter false state signature)

theorem event_ownership_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (signature : StateEventOwnership issued) :
    StateEventOwnership (computedState p thread issued) := by
  intro event operation member eventMemory
  have old : event∈issued.events := by
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact signature event operation old eventMemory

theorem ComputeSnapshot.event_ownership {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (signature : StateEventOwnership entry) :
    StateEventOwnership snapshot.final := by
  have stageSig:=event_ownership_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 signature
  have waitSig:=snapshot.trace.event_ownership stageSig
  have inputSig:=event_ownership_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=event_ownership_after_multiply p initial thread O _ _ snapshot.data inputSig snapshot.valid
  exact event_ownership_computed_controls p thread snapshot.issued issuedSig

theorem event_ownership_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (signature : StateEventOwnership state) :
    StateEventOwnership (refillDispatch counter tripCount producer state) := by
  apply event_ownership_of_events_equal state _ _ signature
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem event_ownership_refill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final)
    (signature : StateEventOwnership entry) : StateEventOwnership final := by
  have dispatchSig:=event_ownership_refill_dispatch counter tripCount producer entry signature
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : StateEventOwnership first := by
      rw [firstEq]
      exact event_ownership_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=event_ownership_after_tma p initial thread O _ _ _ firstSig dataA.evaluation
    exact event_ownership_after_tma p initial thread O _ _ _ secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.event_ownership {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (signature : StateEventOwnership entry) : StateEventOwnership snapshot.final := by
  have computedSig:=snapshot.computed.event_ownership signature
  have refilledSig:=event_ownership_refill snapshot.refillData computedSig
  apply event_ownership_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.event_ownership {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    StateEventOwnership entry → StateEventOwnership final := by
  induction trace with
  | finish snapshot exit=>intro signature;exact snapshot.event_ownership signature
  | advance snapshot again tail ih=>intro signature;exact ih (snapshot.event_ownership signature)

#print axioms event_ownership_poll
#print axioms WaitTrace.event_ownership
#print axioms event_ownership_computed_controls
#print axioms ComputeSnapshot.event_ownership
#print axioms event_ownership_refill_dispatch
#print axioms event_ownership_refill
#print axioms IterationSnapshot.event_ownership
#print axioms LoopTrace.event_ownership

/-- The actual loop prefix writes only shared storage. Fixed launch
inputs are read from their immutable image; no memory-law premise is used. -/
theorem RawExecutionSnapshot.loop_event_ownership {p : Params} {initial : InitialMemory}
    {profile : MachineProfile} {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StateEventOwnership snapshot.loopFinal := by
  have fixed:=actual_fixed_entry p profile initial a b pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameters : StateEventOwnership (runState p profile initial thread O 4):=by
    rw [fixed];exact fixed_entry_event_ownership p thread
  have entry:=event_ownership_prefill_entry p thread _ parameters
  have prefill:=event_ownership_prefill snapshot.entry.prefillData entry
  have ready:=event_ownership_loop_ready p thread _ prefill
  exact snapshot.loopTrace.event_ownership ready

#print axioms RawExecutionSnapshot.loop_event_ownership
end HopperMatmulParam
