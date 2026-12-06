import Kernels.HopperMatmulParam.NonprogramBarrierEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem nonprogram_barrier_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (signature : NonprogramBarrierState state) :
    NonprogramBarrierState (pollResult p thread counter success state) := by
  intro event member origin record equal nonprogram
  cases origin <;> cases nonprogram
  all_goals
    rw [equal] at member
    have old : event∈state.events := by
      cases success <;>
        simpa [equal,pollResult,waitResult,MachineState.advance,MachineState.write] using member
    exact signature event old _ record equal rfl

theorem WaitTrace.nonprogram_barrier {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    NonprogramBarrierState entry → NonprogramBarrierState final := by
  induction trace with
  | success state answer=>intro signature;exact nonprogram_barrier_poll p thread counter true state signature
  | retry state count final answer tail ih=>
    intro signature
    exact ih (nonprogram_barrier_poll p thread counter false state signature)

theorem nonprogram_barrier_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (signature : NonprogramBarrierState issued) :
    NonprogramBarrierState (computedState p thread issued) := by
  intro event member origin record equal nonprogram
  cases origin <;> cases nonprogram
  all_goals
    rw [equal] at member
    have old : event∈issued.events := by
      simpa [equal,computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
        MachineState.emitKinds,MachineState.advance] using member
    exact signature event old _ record equal rfl

theorem ComputeSnapshot.nonprogram_barrier {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (signature : NonprogramBarrierState entry) :
    NonprogramBarrierState snapshot.final := by
  have stageSig:=nonprogram_barrier_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 signature
  have waitSig:=snapshot.trace.nonprogram_barrier stageSig
  have inputSig:=nonprogram_barrier_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=nonprogram_barrier_after_multiply p initial thread O _ _ snapshot.data inputSig snapshot.valid
  exact nonprogram_barrier_computed_controls p thread snapshot.issued issuedSig

theorem nonprogram_barrier_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (signature : NonprogramBarrierState state) :
    NonprogramBarrierState (refillDispatch counter tripCount producer state) := by
  apply nonprogram_barrier_of_events_equal state _ _ signature
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem nonprogram_barrier_refill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final)
    (signature : NonprogramBarrierState entry) : NonprogramBarrierState final := by
  have dispatchSig:=nonprogram_barrier_refill_dispatch counter tripCount producer entry signature
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : NonprogramBarrierState first := by
      rw [firstEq]
      exact nonprogram_barrier_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=nonprogram_barrier_after_tma p initial thread O _ _ _ firstSig dataA.evaluation
    exact nonprogram_barrier_after_tma p initial thread O _ _ _ secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.nonprogram_barrier {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (signature : NonprogramBarrierState entry) : NonprogramBarrierState snapshot.final := by
  have computedSig:=snapshot.computed.nonprogram_barrier signature
  have refilledSig:=nonprogram_barrier_refill snapshot.refillData computedSig
  apply nonprogram_barrier_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.nonprogram_barrier {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    NonprogramBarrierState entry → NonprogramBarrierState final := by
  induction trace with
  | finish snapshot exit=>intro signature;exact snapshot.nonprogram_barrier signature
  | advance snapshot again tail ih=>intro signature;exact ih (snapshot.nonprogram_barrier signature)

#print axioms nonprogram_barrier_poll
#print axioms WaitTrace.nonprogram_barrier
#print axioms nonprogram_barrier_computed_controls
#print axioms ComputeSnapshot.nonprogram_barrier
#print axioms nonprogram_barrier_refill_dispatch
#print axioms nonprogram_barrier_refill
#print axioms IterationSnapshot.nonprogram_barrier
#print axioms LoopTrace.nonprogram_barrier
end HopperMatmulParam
