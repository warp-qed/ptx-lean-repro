import Kernels.HopperMatmulParam.SourceEventFormsEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem source_forms_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (source_forms : SourceEventForms state) :
    SourceEventForms (pollResult p thread counter success state) := by
  intro event member
  cases success <;>
    simp [pollResult,waitResult,MachineState.advance,MachineState.write] at member <;>
    rcases member with old | rfl
  all_goals first | exact source_forms event old | trivial

theorem WaitTrace.source_forms {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    SourceEventForms entry → SourceEventForms final := by
  induction trace with
  | success state answer=>intro source_forms;exact source_forms_poll p thread counter true state source_forms
  | retry state count final answer tail ih=>
    intro source_forms
    exact ih (source_forms_poll p thread counter false state source_forms)

theorem source_forms_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (source_forms : SourceEventForms issued) :
    SourceEventForms (computedState p thread issued) := by
  intro event member
  simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
    MachineState.emitKinds,MachineState.advance] at member
  rcases member with old | rfl | rfl | rfl | rfl | rfl | rfl
  · exact source_forms event old
  all_goals first
    | exact ⟨_,rfl,rfl,rfl,rfl⟩
    | exact ⟨_,rfl,rfl,rfl,rfl,rfl,rfl⟩
    | trivial

theorem ComputeSnapshot.source_forms {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (source_forms : SourceEventForms entry) :
    SourceEventForms snapshot.final := by
  have stageSig:=source_forms_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 source_forms
  have waitSig:=snapshot.trace.source_forms stageSig
  have inputSig:=source_forms_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=source_forms_after_multiply p initial thread O _ _ snapshot.data inputSig snapshot.valid
  exact source_forms_computed_controls p thread snapshot.issued issuedSig

theorem source_forms_refill_dispatch (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (source_forms : SourceEventForms state) :
    SourceEventForms (refillDispatch counter tripCount producer state) := by
  apply source_forms_of_events_equal state _ _ source_forms
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem source_forms_refill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final)
    (source_forms : SourceEventForms entry) : SourceEventForms final := by
  have dispatchSig:=source_forms_refill_dispatch counter tripCount producer entry source_forms
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : SourceEventForms first := by
      rw [firstEq]
      exact source_forms_expect p thread (stageIndex counter) _ dispatchSig
    have secondSig:=source_forms_after_tma p initial thread O _ _ _ firstSig dataA.evaluation
    exact source_forms_after_tma p initial thread O _ _ _ secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.source_forms {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (source_forms : SourceEventForms entry) : SourceEventForms snapshot.final := by
  have computedSig:=snapshot.computed.source_forms source_forms
  have refilledSig:=source_forms_refill snapshot.refillData computedSig
  apply source_forms_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.source_forms {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final) :
    SourceEventForms entry → SourceEventForms final := by
  induction trace with
  | finish snapshot exit=>intro source_forms;exact snapshot.source_forms source_forms
  | advance snapshot again tail ih=>intro source_forms;exact ih (snapshot.source_forms source_forms)

#print axioms source_forms_poll
#print axioms WaitTrace.source_forms
#print axioms source_forms_computed_controls
#print axioms ComputeSnapshot.source_forms
#print axioms source_forms_refill_dispatch
#print axioms source_forms_refill
#print axioms IterationSnapshot.source_forms
#print axioms LoopTrace.source_forms
end HopperMatmulParam
