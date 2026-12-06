import Kernels.HopperMatmulParam.SharedWriteEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem shared_writes_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (signature : StateSharedWrites state) :
    StateSharedWrites (pollResult p thread counter success state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    cases success <;> simp [pollResult,waitResult,MachineState.advance,MachineState.write] at member
    all_goals aesop (add simp Event.memory?)
  exact signature event operation access old eventMemory write

theorem WaitTrace.shared_writes {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    StateSharedWrites entry → StateSharedWrites final := by
  induction trace with
  | success state answer=>intro signature;exact shared_writes_poll p thread counter true state signature
  | retry state count final answer tail ih=>
    intro signature
    exact ih (shared_writes_poll p thread counter false state signature)

theorem shared_writes_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (signature : StateSharedWrites issued) :
    StateSharedWrites (computedState p thread issued) := by
  intro event operation access member eventMemory write
  have old : event∈issued.events := by
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact signature event operation access old eventMemory write

theorem ComputeSnapshot.shared_writes {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (signature : StateSharedWrites entry) :
    StateSharedWrites snapshot.final := by
  have stageSig:=shared_writes_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 signature
  have waitSig:=snapshot.trace.shared_writes stageSig
  have inputSig:=shared_writes_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=shared_writes_after_multiply p initial thread O _ _ snapshot.data inputSig snapshot.valid
  exact shared_writes_computed_controls p thread snapshot.issued issuedSig

theorem shared_writes_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (signature : StateSharedWrites state) :
    StateSharedWrites (refillDispatch counter tripCount producer state) := by
  apply shared_writes_of_events_equal state _ _ signature
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem shared_writes_refill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final)
    (signature : StateSharedWrites entry) : StateSharedWrites final := by
  have dispatchSig:=shared_writes_refill_dispatch counter tripCount producer entry signature
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : StateSharedWrites first := by
      rw [firstEq]
      exact shared_writes_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=shared_writes_after_tma p initial thread O _ _ _ rfl firstSig dataA.evaluation
    exact shared_writes_after_tma p initial thread O _ _ _ rfl secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.shared_writes {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (signature : StateSharedWrites entry) : StateSharedWrites snapshot.final := by
  have computedSig:=snapshot.computed.shared_writes signature
  have refilledSig:=shared_writes_refill snapshot.refillData computedSig
  apply shared_writes_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.shared_writes {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    StateSharedWrites entry → StateSharedWrites final := by
  induction trace with
  | finish snapshot exit=>intro signature;exact snapshot.shared_writes signature
  | advance snapshot again tail ih=>intro signature;exact ih (snapshot.shared_writes signature)

#print axioms shared_writes_poll
#print axioms WaitTrace.shared_writes
#print axioms shared_writes_computed_controls
#print axioms ComputeSnapshot.shared_writes
#print axioms shared_writes_refill_dispatch
#print axioms shared_writes_refill
#print axioms IterationSnapshot.shared_writes
#print axioms LoopTrace.shared_writes

/-- The actual loop prefix writes only shared storage. Fixed launch
inputs are read from their immutable image; no memory-law premise is used. -/
theorem RawExecutionSnapshot.loop_shared_writes {p : Params} {initial : InitialMemory}
    {profile : MachineProfile} {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StateSharedWrites snapshot.loopFinal := by
  have fixed:=actual_fixed_entry p profile initial a b pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameters : StateSharedWrites (runState p profile initial thread O 4):=by
    rw [fixed];exact fixed_entry_shared_writes p thread
  have entry:=shared_writes_prefill_entry p thread _ parameters
  have prefill:=shared_writes_prefill snapshot.entry.prefillData entry
  have ready:=shared_writes_loop_ready p thread _ prefill
  exact snapshot.loopTrace.shared_writes ready

#print axioms RawExecutionSnapshot.loop_shared_writes
end HopperMatmulParam
