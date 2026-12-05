import Kernels.HopperMatmul.NoOrdinaryFenceEntryProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem ordinary_fence_free_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (ordinary_fence_free : OrdinaryFenceFreeState state) :
    OrdinaryFenceFreeState (pollResult p thread counter success state) := by
  intro event member origin semantics scope equal
  rw [equal] at member
  have old : (⟨origin,.fence semantics scope⟩:Event SymbolicByte)∈state.events := by
    cases success <;>
      simpa [pollResult,waitResult,MachineState.advance,MachineState.write] using member
  exact ordinary_fence_free _ old origin semantics scope rfl

theorem WaitTrace.ordinary_fence_free {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    OrdinaryFenceFreeState entry → OrdinaryFenceFreeState final := by
  induction trace with
  | success state answer=>intro ordinary_fence_free;exact ordinary_fence_free_poll p thread counter true state ordinary_fence_free
  | retry state count final answer tail ih=>
    intro ordinary_fence_free
    exact ih (ordinary_fence_free_poll p thread counter false state ordinary_fence_free)

theorem ordinary_fence_free_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (ordinary_fence_free : OrdinaryFenceFreeState issued) :
    OrdinaryFenceFreeState (computedState p thread issued) := by
  intro event member origin semantics scope equal
  rw [equal] at member
  have old : (⟨origin,.fence semantics scope⟩:Event SymbolicByte)∈issued.events := by
    simpa [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] using member
  exact ordinary_fence_free _ old origin semantics scope rfl

theorem ComputeSnapshot.ordinary_fence_free {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p thread O counter entry) (ordinary_fence_free : OrdinaryFenceFreeState entry) :
    OrdinaryFenceFreeState snapshot.final := by
  have stageSig:=ordinary_fence_free_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 ordinary_fence_free
  have waitSig:=snapshot.trace.ordinary_fence_free stageSig
  have inputSig:=ordinary_fence_free_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=ordinary_fence_free_after_multiply p thread O _ _ snapshot.data inputSig snapshot.valid
  exact ordinary_fence_free_computed_controls p thread snapshot.issued issuedSig

theorem ordinary_fence_free_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (ordinary_fence_free : OrdinaryFenceFreeState state) :
    OrdinaryFenceFreeState (refillDispatch counter tripCount producer state) := by
  apply ordinary_fence_free_of_events_equal state _ _ ordinary_fence_free
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem ordinary_fence_free_refill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p thread O counter tripCount producer entry final)
    (ordinary_fence_free : OrdinaryFenceFreeState entry) : OrdinaryFenceFreeState final := by
  have dispatchSig:=ordinary_fence_free_refill_dispatch counter tripCount producer entry ordinary_fence_free
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : OrdinaryFenceFreeState first := by
      rw [firstEq]
      exact ordinary_fence_free_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=ordinary_fence_free_after_tma p thread O _ _ _ firstSig dataA.evaluation
    exact ordinary_fence_free_after_tma p thread O _ _ _ secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.ordinary_fence_free {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p profile thread O index counter tripCount producer entry)
    (ordinary_fence_free : OrdinaryFenceFreeState entry) : OrdinaryFenceFreeState snapshot.final := by
  have computedSig:=snapshot.computed.ordinary_fence_free ordinary_fence_free
  have refilledSig:=ordinary_fence_free_refill snapshot.refillData computedSig
  apply ordinary_fence_free_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.ordinary_fence_free {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p profile thread O tripCount producer index counter entry count final) :
    OrdinaryFenceFreeState entry → OrdinaryFenceFreeState final := by
  induction trace with
  | finish snapshot exit=>intro ordinary_fence_free;exact snapshot.ordinary_fence_free ordinary_fence_free
  | advance snapshot again tail ih=>intro ordinary_fence_free;exact ih (snapshot.ordinary_fence_free ordinary_fence_free)

#print axioms ordinary_fence_free_poll
#print axioms WaitTrace.ordinary_fence_free
#print axioms ordinary_fence_free_computed_controls
#print axioms ComputeSnapshot.ordinary_fence_free
#print axioms ordinary_fence_free_refill_dispatch
#print axioms ordinary_fence_free_refill
#print axioms IterationSnapshot.ordinary_fence_free
#print axioms LoopTrace.ordinary_fence_free
end HopperMatmul
