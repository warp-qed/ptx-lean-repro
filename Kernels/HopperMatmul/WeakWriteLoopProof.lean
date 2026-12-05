import Kernels.HopperMatmul.WeakWriteEntryProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem weak_writes_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (signature : StateWeakWrites state) :
    StateWeakWrites (pollResult p thread counter success state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    cases success <;> simp [pollResult,waitResult,MachineState.advance,MachineState.write] at member
    all_goals aesop (add simp Event.memory?)
  exact signature event operation access old eventMemory write

theorem WaitTrace.weak_writes {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    StateWeakWrites entry → StateWeakWrites final := by
  induction trace with
  | success state answer=>intro signature;exact weak_writes_poll p thread counter true state signature
  | retry state count final answer tail ih=>
    intro signature
    exact ih (weak_writes_poll p thread counter false state signature)

theorem weak_writes_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (signature : StateWeakWrites issued) :
    StateWeakWrites (computedState p thread issued) := by
  intro event operation access member eventMemory write
  have old : event∈issued.events := by
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact signature event operation access old eventMemory write

theorem ComputeSnapshot.weak_writes {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p thread O counter entry) (signature : StateWeakWrites entry) :
    StateWeakWrites snapshot.final := by
  have stageSig:=weak_writes_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 signature
  have waitSig:=snapshot.trace.weak_writes stageSig
  have inputSig:=weak_writes_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=weak_writes_after_multiply p thread O _ _ snapshot.data inputSig snapshot.valid
  exact weak_writes_computed_controls p thread snapshot.issued issuedSig

theorem weak_writes_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (signature : StateWeakWrites state) :
    StateWeakWrites (refillDispatch counter tripCount producer state) := by
  apply weak_writes_of_events_equal state _ _ signature
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem weak_writes_refill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p thread O counter tripCount producer entry final)
    (signature : StateWeakWrites entry) : StateWeakWrites final := by
  have dispatchSig:=weak_writes_refill_dispatch counter tripCount producer entry signature
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : StateWeakWrites first := by
      rw [firstEq]
      exact weak_writes_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=weak_writes_after_tma p thread O _ _ _ firstSig dataA.evaluation
    exact weak_writes_after_tma p thread O _ _ _ secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.weak_writes {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p profile thread O index counter tripCount producer entry)
    (signature : StateWeakWrites entry) : StateWeakWrites snapshot.final := by
  have computedSig:=snapshot.computed.weak_writes signature
  have refilledSig:=weak_writes_refill snapshot.refillData computedSig
  apply weak_writes_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.weak_writes {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p profile thread O tripCount producer index counter entry count final) :
    StateWeakWrites entry → StateWeakWrites final := by
  induction trace with
  | finish snapshot exit=>intro signature;exact snapshot.weak_writes signature
  | advance snapshot again tail ih=>intro signature;exact ih (snapshot.weak_writes signature)

#print axioms weak_writes_poll
#print axioms WaitTrace.weak_writes
#print axioms weak_writes_computed_controls
#print axioms ComputeSnapshot.weak_writes
#print axioms weak_writes_refill_dispatch
#print axioms weak_writes_refill
#print axioms IterationSnapshot.weak_writes
#print axioms LoopTrace.weak_writes
end HopperMatmul
