import Kernels.HopperMatmul.WriteSpaceEntryProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem write_spaces_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (signature : StateWriteSpaces state) :
    StateWriteSpaces (pollResult p thread counter success state) := by
  intro event operation access member eventMemory write
  have old : event∈state.events := by
    cases success <;> simp [pollResult,waitResult,MachineState.advance,MachineState.write] at member
    all_goals aesop (add simp Event.memory?)
  exact signature event operation access old eventMemory write

theorem WaitTrace.write_spaces {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    StateWriteSpaces entry → StateWriteSpaces final := by
  induction trace with
  | success state answer=>intro signature;exact write_spaces_poll p thread counter true state signature
  | retry state count final answer tail ih=>
    intro signature
    exact ih (write_spaces_poll p thread counter false state signature)

theorem write_spaces_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (signature : StateWriteSpaces issued) :
    StateWriteSpaces (computedState p thread issued) := by
  intro event operation access member eventMemory write
  have old : event∈issued.events := by
    simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] at member
    aesop (add simp Event.memory?)
  exact signature event operation access old eventMemory write

theorem ComputeSnapshot.write_spaces {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p thread O counter entry) (signature : StateWriteSpaces entry) :
    StateWriteSpaces snapshot.final := by
  have stageSig:=write_spaces_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 signature
  have waitSig:=snapshot.trace.write_spaces stageSig
  have inputSig:=write_spaces_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=write_spaces_after_multiply p thread O _ _ snapshot.data inputSig snapshot.valid
  exact write_spaces_computed_controls p thread snapshot.issued issuedSig

theorem write_spaces_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (signature : StateWriteSpaces state) :
    StateWriteSpaces (refillDispatch counter tripCount producer state) := by
  apply write_spaces_of_events_equal state _ _ signature
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem write_spaces_refill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p thread O counter tripCount producer entry final)
    (signature : StateWriteSpaces entry) : StateWriteSpaces final := by
  have dispatchSig:=write_spaces_refill_dispatch counter tripCount producer entry signature
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : StateWriteSpaces first := by
      rw [firstEq]
      exact write_spaces_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=write_spaces_after_tma p thread O _ _ _ rfl firstSig dataA.evaluation
    exact write_spaces_after_tma p thread O _ _ _ rfl secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.write_spaces {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p profile thread O index counter tripCount producer entry)
    (signature : StateWriteSpaces entry) : StateWriteSpaces snapshot.final := by
  have computedSig:=snapshot.computed.write_spaces signature
  have refilledSig:=write_spaces_refill snapshot.refillData computedSig
  apply write_spaces_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.write_spaces {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p profile thread O tripCount producer index counter entry count final) :
    StateWriteSpaces entry → StateWriteSpaces final := by
  induction trace with
  | finish snapshot exit=>intro signature;exact snapshot.write_spaces signature
  | advance snapshot again tail ih=>intro signature;exact ih (snapshot.write_spaces signature)

#print axioms write_spaces_poll
#print axioms WaitTrace.write_spaces
#print axioms write_spaces_computed_controls
#print axioms ComputeSnapshot.write_spaces
#print axioms write_spaces_refill_dispatch
#print axioms write_spaces_refill
#print axioms IterationSnapshot.write_spaces
#print axioms LoopTrace.write_spaces
end HopperMatmul
