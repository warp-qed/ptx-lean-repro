import Kernels.HopperMatmulParam.CopyWriteEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem copy_writes_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (signature : StateCopyWrites state) :
    StateCopyWrites (pollResult p thread counter success state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    cases success <;> simp [pollResult,waitResult,MachineState.advance,MachineState.write] at member
    all_goals aesop (add simp Event.memory?)
  simpa only [poll_bulk_issue_projection] using signature event operation access old eventMemory write

theorem WaitTrace.copy_writes {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    StateCopyWrites entry → StateCopyWrites final := by
  induction trace with
  | success state answer=>intro signature;exact copy_writes_poll p thread counter true state signature
  | retry state count final answer tail ih=>
    intro signature
    exact ih (copy_writes_poll p thread counter false state signature)

theorem copy_writes_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (signature : StateCopyWrites issued) :
    StateCopyWrites (computedState p thread issued) := by
  intro event operation access member eventMemory write
  have old : event∈issued.events := by
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] at member
    aesop (add simp Event.memory?)
  simpa only [computed_controls_bulk_issue_projection] using signature event operation access old eventMemory write

theorem ComputeSnapshot.copy_writes {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (signature : StateCopyWrites entry) :
    StateCopyWrites snapshot.final := by
  have stageSig:=copy_writes_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 signature
  have waitSig:=snapshot.trace.copy_writes stageSig
  have inputSig:=copy_writes_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=copy_writes_after_multiply p initial thread O _ _ snapshot.data inputSig snapshot.valid
  exact copy_writes_computed_controls p thread snapshot.issued issuedSig

theorem copy_writes_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (signature : StateCopyWrites state) :
    StateCopyWrites (refillDispatch counter tripCount producer state) := by
  apply copy_writes_of_events_equal state _ _ signature
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem copy_writes_refill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final)
    (signature : StateCopyWrites entry) : StateCopyWrites final := by
  have dispatchSig:=copy_writes_refill_dispatch counter tripCount producer entry signature
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : StateCopyWrites first := by
      rw [firstEq]
      exact copy_writes_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=copy_writes_after_tma p initial thread O _ _ _ firstSig dataA.evaluation
    exact copy_writes_after_tma p initial thread O _ _ _ secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.copy_writes {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (signature : StateCopyWrites entry) : StateCopyWrites snapshot.final := by
  have computedSig:=snapshot.computed.copy_writes signature
  have refilledSig:=copy_writes_refill snapshot.refillData computedSig
  apply copy_writes_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.copy_writes {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    StateCopyWrites entry → StateCopyWrites final := by
  induction trace with
  | finish snapshot exit=>intro signature;exact snapshot.copy_writes signature
  | advance snapshot again tail ih=>intro signature;exact ih (snapshot.copy_writes signature)

#print axioms copy_writes_poll
#print axioms WaitTrace.copy_writes
#print axioms copy_writes_computed_controls
#print axioms ComputeSnapshot.copy_writes
#print axioms copy_writes_refill_dispatch
#print axioms copy_writes_refill
#print axioms IterationSnapshot.copy_writes
#print axioms LoopTrace.copy_writes

/-- The actual loop prefix writes only shared storage. Fixed launch
inputs are read from their immutable image; no memory-law premise is used. -/
theorem RawExecutionSnapshot.loop_copy_writes {p : Params} {initial : InitialMemory}
    {profile : MachineProfile} {thread : ThreadCoord (geometry p)} {O : Oracle} {steps : Nat}
    (snapshot : RawExecutionSnapshot p initial profile thread O steps)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b) :
    StateCopyWrites snapshot.loopFinal := by
  have fixed:=actual_fixed_entry p profile initial a b pre thread O
  change runState p profile initial thread O 4=fixedEntry p thread at fixed
  have parameters : StateCopyWrites (runState p profile initial thread O 4):=by
    rw [fixed];exact fixed_entry_copy_writes p thread
  have entry:=copy_writes_prefill_entry p thread _ parameters
  have prefill:=copy_writes_prefill snapshot.entry.prefillData entry
  have ready:=copy_writes_loop_ready p thread _ prefill
  exact snapshot.loopTrace.copy_writes ready

#print axioms RawExecutionSnapshot.loop_copy_writes
end HopperMatmulParam
