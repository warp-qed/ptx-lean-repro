import Kernels.HopperMatmulParam.ProgramMBarrierShapeEntryProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem barrier_shape_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (property : ProgramBarrierShapeState p thread state) :
    ProgramBarrierShapeState p thread (pollResult p thread counter success state) := by
  apply control_property_append state _
    ⟨(geometry p).threadId thread,state.instruction,0,0⟩
    ⟨objectAddress p thread (stageIndex counter),.acquire,.cta,
      .wait ⟨.primary,.parity (phaseWord counter),success,none⟩⟩ _ property (.wait counter success)
  cases success <;> rfl

theorem WaitTrace.barrier_shape {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    ProgramBarrierShapeState p thread entry → ProgramBarrierShapeState p thread final := by
  induction trace with
  | success state answer=>intro signature;exact barrier_shape_poll p thread counter true state signature
  | retry state count final answer tail ih=>
    intro signature
    exact ih (barrier_shape_poll p thread counter false state signature)

theorem barrier_shape_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (signature : ProgramBarrierShapeState p thread issued) :
    ProgramBarrierShapeState p thread (computedState p thread issued) := by
  intro event member point record equal
  rw [equal] at member
  have old : (⟨.program point,.mbarrier record⟩:Event SymbolicByte)∈issued.events := by
    simpa [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,
      MachineState.emitKinds,MachineState.advance] using member
  exact signature _ old point record rfl

theorem ComputeSnapshot.barrier_shape {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p initial thread O counter entry) (signature : ProgramBarrierShapeState p thread entry) :
    ProgramBarrierShapeState p thread snapshot.final := by
  have stageSig:=control_property_of_events_equal entry (stagePrefix counter entry 8)
    (stage_frame counter entry 8 (by decide)).2.2.2.2 signature
  have waitSig:=snapshot.trace.barrier_shape stageSig
  have inputSig:=control_property_of_events_equal snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    (descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2 waitSig
  have issuedSig:=control_property_after_multiply p initial thread O _ _ snapshot.data inputSig snapshot.valid
  exact barrier_shape_computed_controls p thread snapshot.issued issuedSig

theorem barrier_shape_refill_dispatch {p : Params} {thread : ThreadCoord (geometry p)} (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (signature : ProgramBarrierShapeState p thread state) :
    ProgramBarrierShapeState p thread (refillDispatch counter tripCount producer state) := by
  apply control_property_of_events_equal state _ _ signature
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
      refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]

theorem barrier_shape_refill {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p initial thread O counter tripCount producer entry final)
    (signature : ProgramBarrierShapeState p thread entry)
    (producerCorrect : producer=producerFlag p thread) : ProgramBarrierShapeState p thread final := by
  have dispatchSig:=barrier_shape_refill_dispatch counter tripCount producer entry signature
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstSig : ProgramBarrierShapeState p thread first := by
      rw [firstEq]
      have activeProducer : producerFlag p thread=true := by
        rw [←producerCorrect]
        cases producer
        · simp at active
        · rfl
      exact barrier_shape_expect p thread (stageIndex counter) _ dispatchSig activeProducer
    have secondSig:=control_property_after_tma p initial thread O _ _ _ firstSig dataA.evaluation
    exact control_property_after_tma p initial thread O _ _ _ secondSig dataB.evaluation
  · rw [finalEq];exact dispatchSig

theorem IterationSnapshot.barrier_shape {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (signature : ProgramBarrierShapeState p thread entry)
    (producerCorrect : producer=producerFlag p thread) : ProgramBarrierShapeState p thread snapshot.final := by
  have computedSig:=snapshot.computed.barrier_shape signature
  have refilledSig:=barrier_shape_refill snapshot.refillData computedSig producerCorrect
  apply control_property_of_events_equal snapshot.refilled _ _ refilledSig
  cases flag : loopFlag counter tripCount <;>
    simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
      MachineState.advance,MachineState.write]

theorem LoopTrace.barrier_shape {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p initial profile thread O tripCount producer index counter entry count final)
    (producerCorrect : producer=producerFlag p thread) :
    ProgramBarrierShapeState p thread entry → ProgramBarrierShapeState p thread final := by
  induction trace with
  | finish snapshot exit=>intro signature;exact snapshot.barrier_shape signature producerCorrect
  | advance snapshot again tail ih=>intro signature;exact ih (snapshot.barrier_shape signature producerCorrect)

#print axioms barrier_shape_poll
#print axioms WaitTrace.barrier_shape
#print axioms barrier_shape_computed_controls
#print axioms ComputeSnapshot.barrier_shape
#print axioms barrier_shape_refill_dispatch
#print axioms barrier_shape_refill
#print axioms IterationSnapshot.barrier_shape
#print axioms LoopTrace.barrier_shape
end HopperMatmulParam
