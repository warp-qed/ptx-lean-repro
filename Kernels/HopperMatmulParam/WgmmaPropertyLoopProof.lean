import Kernels.HopperMatmulParam.WgmmaPropertyEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
variable {P : WgmmaIssueProperty}

theorem issue_property_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (issue_property : WgmmaPropertyState P state) :
    WgmmaPropertyState P (pollResult p thread counter success state) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈state.events := by
    cases success <;>
      simpa [pollResult,waitResult,MachineState.advance,MachineState.write] using member
  exact issue_property _ old point n record rfl

theorem WaitTrace.issue_property {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    WgmmaPropertyState P entry → WgmmaPropertyState P final := by
  induction trace with
  | success state answer=>intro issue_property;exact issue_property_poll p thread counter true state issue_property
  | retry state count final answer tail ih=>
    intro issue_property
    exact ih (issue_property_poll p thread counter false state issue_property)

theorem issue_property_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (issue_property : WgmmaPropertyState P issued) :
    WgmmaPropertyState P (computedState p thread issued) := by
  intro event member point n record equal
  rw [equal] at member
  have old : (⟨.program point,.wgmmaIssue n record⟩:Event SymbolicByte)∈issued.events := by
    simpa [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] using member
  exact issue_property _ old point n record rfl

theorem ComputeSnapshot.issue_property {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (issue_property : WgmmaPropertyState P entry)
    (satisfied : P ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.waited 5).instruction,0,0⟩
      multiplySpec.n (snapshot.data.record (descriptorPrefix counter snapshot.waited 5))) :
    WgmmaPropertyState P snapshot.final := by
  have stageSig:=issue_property_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 issue_property
  have waitSig:=snapshot.trace.issue_property stageSig
  have inputSig:=issue_property_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=issue_property_after_multiply p initial thread O _ _ snapshot.data inputSig snapshot.valid satisfied
  exact issue_property_computed_controls p thread snapshot.issued issuedSig

theorem issue_property_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (issue_property : WgmmaPropertyState P state) :
    WgmmaPropertyState P (refillDispatch counter tripCount producer state) := by
  apply issue_property_of_events_equal state _ _ issue_property
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem issue_property_refill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final)
    (issue_property : WgmmaPropertyState P entry) : WgmmaPropertyState P final := by
  have dispatchSig:=issue_property_refill_dispatch counter tripCount producer entry issue_property
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : WgmmaPropertyState P first := by
      rw [firstEq]
      exact issue_property_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=issue_property_after_tma p initial thread O _ _ _ firstSig dataA.evaluation
    exact issue_property_after_tma p initial thread O _ _ _ secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.issue_property {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (issue_property : WgmmaPropertyState P entry)
    (satisfied : P ⟨(geometry p).threadId thread,(descriptorPrefix counter snapshot.computed.waited 5).instruction,0,0⟩
      multiplySpec.n (snapshot.computed.data.record (descriptorPrefix counter snapshot.computed.waited 5))) :
    WgmmaPropertyState P snapshot.final := by
  have computedSig:=snapshot.computed.issue_property issue_property satisfied
  have refilledSig:=issue_property_refill snapshot.refillData computedSig
  apply issue_property_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]


#print axioms ComputeSnapshot.issue_property
#print axioms IterationSnapshot.issue_property
end HopperMatmulParam
