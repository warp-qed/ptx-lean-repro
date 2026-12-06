import Kernels.HopperMatmulParam.WgmmaSignatureEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem signature_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (signature : SignatureState state) :
    SignatureState (pollResult p thread counter success state) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    cases success <;>
      simpa [pollResult,waitResult,MachineState.advance,MachineState.write] using member
  exact signature _ old point n record rfl

theorem WaitTrace.signature {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    SignatureState entry → SignatureState final := by
  induction trace with
  | success state answer=>intro signature;exact signature_poll p thread counter true state signature
  | retry state count final answer tail ih=>
    intro signature
    exact ih (signature_poll p thread counter false state signature)

theorem signature_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (signature : SignatureState issued) :
    SignatureState (computedState p thread issued) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈issued.events := by
    simpa [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] using member
  exact signature _ old point n record rfl

theorem ComputeSnapshot.signature {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (signature : SignatureState entry) :
    SignatureState snapshot.final := by
  have stageSig:=signature_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 signature
  have waitSig:=snapshot.trace.signature stageSig
  have inputSig:=signature_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=signature_after_multiply p initial thread O _ _ snapshot.data inputSig snapshot.valid
  exact signature_computed_controls p thread snapshot.issued issuedSig

theorem signature_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (signature : SignatureState state) :
    SignatureState (refillDispatch counter tripCount producer state) := by
  apply signature_of_events_equal state _ _ signature
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem signature_refill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final)
    (signature : SignatureState entry) : SignatureState final := by
  have dispatchSig:=signature_refill_dispatch counter tripCount producer entry signature
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : SignatureState first := by
      rw [firstEq]
      exact signature_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=signature_after_tma p initial thread O _ _ _ firstSig dataA.evaluation
    exact signature_after_tma p initial thread O _ _ _ secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.signature {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (signature : SignatureState entry) : SignatureState snapshot.final := by
  have computedSig:=snapshot.computed.signature signature
  have refilledSig:=signature_refill snapshot.refillData computedSig
  apply signature_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.signature {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    SignatureState entry → SignatureState final := by
  induction trace with
  | finish snapshot exit=>intro signature;exact snapshot.signature signature
  | advance snapshot again tail ih=>intro signature;exact ih (snapshot.signature signature)

#print axioms signature_poll
#print axioms WaitTrace.signature
#print axioms signature_computed_controls
#print axioms ComputeSnapshot.signature
#print axioms signature_refill_dispatch
#print axioms signature_refill
#print axioms IterationSnapshot.signature
#print axioms LoopTrace.signature
end HopperMatmulParam
