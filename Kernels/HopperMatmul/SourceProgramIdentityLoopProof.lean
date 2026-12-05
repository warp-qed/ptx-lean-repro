import Kernels.HopperMatmul.SourceProgramIdentityEntryProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem program_identity_poll (p : Params) (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (success : Bool) (state : MachineState) (property : StateProgramIdentity ((geometry p).threadId thread) state) :
    StateProgramIdentity ((geometry p).threadId thread) (pollResult p thread counter success state):=by
  let kind : EventKind SymbolicByte:=.mbarrier
    ⟨objectAddress p thread (stageIndex counter),.acquire,.cta,
      .wait ⟨.primary,.parity (phaseWord counter),success,none⟩⟩
  have emitted:=MachineState.emit_one_program_identity state (geometry p) thread kind property
    (by intro use bad;dsimp only [kind] at bad;cases bad)
  apply state_program_identity_of_events_equal _ ((state.emitKinds (geometry p) thread [kind]).advance) _ _ _ emitted
  · cases success <;> rfl
  · cases success <;> change state.instruction+1 ≤ state.instruction+1+1 <;> omega

theorem WaitTrace.program_identity {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    StateProgramIdentity ((geometry p).threadId thread) entry →
      StateProgramIdentity ((geometry p).threadId thread) final:=by
  induction trace with
  | success state answer=>intro property;exact program_identity_poll p thread counter true state property
  | retry state count final answer tail ih=>
    intro property
    exact ih (program_identity_poll p thread counter false state property)

theorem program_identity_computed_controls (p : Params) (thread : ThreadCoord (geometry p))
    (issued : MachineState) (property : StateProgramIdentity ((geometry p).threadId thread) issued) :
    StateProgramIdentity ((geometry p).threadId thread) (computedState p thread issued):=by
  have commit:=MachineState.emit_two_program_identity issued (geometry p) thread
    (.wgmmaControl ⟨issued.pc,.commit⟩) (.asyncCommit .wgmma) property (by intro use bad;cases bad)
  change StateProgramIdentity _ (afterCommit p thread issued) at commit
  have waited:=MachineState.emit_two_program_identity (afterCommit p thread issued) (geometry p) thread
    (.wgmmaControl ⟨(afterCommit p thread issued).pc,.wait 0⟩) (.asyncWait ⟨.wgmma,0,.full⟩)
    commit (by intro use bad;cases bad)
  change StateProgramIdentity _ (afterWaitGroup p thread (afterCommit p thread issued)) at waited
  exact MachineState.emit_two_program_identity _ (geometry p) thread
    (.barrierArrive ⟨0,none,true⟩) (.barrierReturn ⟨0,none,true⟩) waited (by intro use bad;cases bad)

theorem ComputeSnapshot.program_identity {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState}
    (snapshot : ComputeSnapshot p thread O counter entry)
    (property : StateProgramIdentity ((geometry p).threadId thread) entry) :
    StateProgramIdentity ((geometry p).threadId thread) snapshot.final:=by
  have stageFrame:=stage_frame counter entry 8 (by decide)
  have stageIdentity:=state_program_identity_of_events_equal _ entry (stagePrefix counter entry 8)
    stageFrame.2.2.2.2 (by rw [stageFrame.2.2.2.1];omega) property
  have waited:=snapshot.trace.program_identity stageIdentity
  have inputFrame:=descriptor_frame counter snapshot.waited 5 (by decide)
  have inputIdentity:=state_program_identity_of_events_equal _ snapshot.waited (descriptorPrefix counter snapshot.waited 5)
    inputFrame.2.2.2.2 (by rw [inputFrame.2.2.2.1];omega) waited
  have issued:=snapshot.data.program_identity _ _ (geometry p) thread (memory p) O inputIdentity snapshot.valid
  exact program_identity_computed_controls p thread snapshot.issued issued

theorem program_identity_refill_dispatch (p : Params) (thread : ThreadCoord (geometry p))
    (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) (property : StateProgramIdentity ((geometry p).threadId thread) state) :
    StateProgramIdentity ((geometry p).threadId thread) (refillDispatch counter tripCount producer state):=by
  apply state_program_identity_of_events_equal _ state _ _ _ property
  · cases flag : refillFlag counter tripCount <;> cases producer <;>
      simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
        refillCompare,refillAdd,flag,MachineState.write,MachineState.advance]
  · cases flag : refillFlag counter tripCount <;> cases producer <;>
      simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
        refillCompare,refillAdd,flag,MachineState.write,MachineState.advance] <;> omega

theorem program_identity_refill {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p thread O counter tripCount producer entry final)
    (property : StateProgramIdentity ((geometry p).threadId thread) entry) :
    StateProgramIdentity ((geometry p).threadId thread) final:=by
  have dispatchIdentity:=program_identity_refill_dispatch p thread counter tripCount producer entry property
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · have firstIdentity : StateProgramIdentity ((geometry p).threadId thread) first:=by
      rw [firstEq]
      exact program_identity_expect p thread (stageIndex counter) _ dispatchIdentity
    have secondIdentity:=MachineState.program_identity_after_tma _ _ (geometry p) thread (memory p) O _ firstIdentity dataA.evaluation
    exact MachineState.program_identity_after_tma _ _ (geometry p) thread (memory p) O _ secondIdentity dataB.evaluation
  · rw [finalEq];exact dispatchIdentity

theorem IterationSnapshot.program_identity {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p profile thread O index counter tripCount producer entry)
    (property : StateProgramIdentity ((geometry p).threadId thread) entry) :
    StateProgramIdentity ((geometry p).threadId thread) snapshot.final:=by
  have computed:=snapshot.computed.program_identity property
  have refilled:=program_identity_refill snapshot.refillData computed
  apply state_program_identity_of_events_equal _ snapshot.refilled _ _ _ refilled
  · cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write]
  · cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write] <;> omega

theorem LoopTrace.program_identity {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {tripCount : BitVec 32} {producer : Bool}
    {index count : Nat} {counter : BitVec 32} {entry final : MachineState}
    (trace : LoopTrace p profile thread O tripCount producer index counter entry count final) :
    StateProgramIdentity ((geometry p).threadId thread) entry →
      StateProgramIdentity ((geometry p).threadId thread) final:=by
  induction trace with
  | finish snapshot exit=>intro property;exact snapshot.program_identity property
  | advance snapshot again tail ih=>intro property;exact ih (snapshot.program_identity property)

#print axioms program_identity_poll
#print axioms WaitTrace.program_identity
#print axioms program_identity_computed_controls
#print axioms ComputeSnapshot.program_identity
#print axioms program_identity_refill_dispatch
#print axioms program_identity_refill
#print axioms IterationSnapshot.program_identity
#print axioms LoopTrace.program_identity
end HopperMatmul
