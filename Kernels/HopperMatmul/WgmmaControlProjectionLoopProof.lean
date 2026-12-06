import Kernels.HopperMatmul.WgmmaControlProjectionEntryProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- These are the actual phase0/slot0 collective-control records, distinct
from phase1/slot1 asyncCommit and asyncWait notifications. -/
def computeWgmmaControlEvents (p : Params) (thread : ThreadCoord (geometry p)) (issued : MachineState) :
    List (Event SymbolicByte):=
  [⟨.program ⟨(geometry p).threadId thread,issued.instruction,0,0⟩,.wgmmaControl ⟨issued.pc,.commit⟩⟩,
   ⟨.program ⟨(geometry p).threadId thread,issued.instruction+1,0,0⟩,.wgmmaControl ⟨issued.pc+1,.wait 0⟩⟩]

theorem poll_wgmma_control_projection (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (state : MachineState) :
    wgmmaControlEvents (pollResult p thread counter success state).events=wgmmaControlEvents state.events:=by
  cases success <;> simp [pollResult,waitResult,MachineState.advance,MachineState.write,
    wgmmaControlEvents,Event.wgmmaControlOnly?]

theorem WaitTrace.wgmma_control_projection {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    wgmmaControlEvents final.events=wgmmaControlEvents entry.events:=by
  induction trace with
  | success state answer=>exact poll_wgmma_control_projection p thread counter true state
  | retry state count final answer tail ih=>
    exact ih.trans (poll_wgmma_control_projection p thread counter false state)

theorem computed_controls_wgmma_control_projection (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    wgmmaControlEvents (computedState p thread state).events=wgmmaControlEvents state.events++
      computeWgmmaControlEvents p thread state:=by
  simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,MachineState.emitKinds,MachineState.advance,
    wgmmaControlEvents,Event.wgmmaControlOnly?,computeWgmmaControlEvents,List.append_assoc,List.filterMap_cons,List.filterMap_nil]

theorem ComputeSnapshot.wgmma_control_projection {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState} (snapshot : ComputeSnapshot p thread O counter entry) :
    wgmmaControlEvents snapshot.final.events=wgmmaControlEvents entry.events++
      computeWgmmaControlEvents p thread snapshot.issued:=by
  have stage:=(stage_frame counter entry 8 (by decide)).2.2.2.2
  have input:=(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2
  change wgmmaControlEvents (computedState p thread snapshot.issued).events=_
  rw [computed_controls_wgmma_control_projection,
    snapshot.data.wgmma_control_projection _ _ (geometry p) thread (memory p) O snapshot.valid,
    input,snapshot.trace.wgmma_control_projection,stage]

theorem refill_dispatch_wgmma_control_projection (counter tripCount : BitVec 32) (producer : Bool)
    (state : MachineState) :
    wgmmaControlEvents (refillDispatch counter tripCount producer state).events=wgmmaControlEvents state.events:=by
  cases flag : refillFlag counter tripCount <;> cases producer <;>
    simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,refillCompare,refillAdd,flag,
      MachineState.advance,MachineState.write]

theorem RefillData.wgmma_control_projection {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter tripCount : BitVec 32} {producer : Bool} {entry final : MachineState}
    (data : RefillData p thread O counter tripCount producer entry final) :
    wgmmaControlEvents final.events=wgmmaControlEvents entry.events:=by
  rcases data with ⟨active,first,second,firstEq,dataA,dataB⟩ | ⟨inactive,finalEq⟩
  · rw [dataB.wgmma_control_projection,dataA.wgmma_control_projection,firstEq,
      expect_wgmma_control_projection,refill_dispatch_wgmma_control_projection]
  · rw [finalEq,refill_dispatch_wgmma_control_projection]

theorem IterationSnapshot.wgmma_control_projection {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p profile thread O index counter tripCount producer entry) :
    wgmmaControlEvents snapshot.final.events=wgmmaControlEvents entry.events++
      computeWgmmaControlEvents p thread snapshot.computed.issued:=by
  have finalEvents : snapshot.final.events=snapshot.refilled.events:=by
    cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,MachineState.advance,MachineState.write]
  rw [finalEvents,snapshot.refillData.wgmma_control_projection]
  exact snapshot.computed.wgmma_control_projection

theorem StoreTrace.wgmma_control_projection {p : Params} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p thread pointer values entry count final) :
    wgmmaControlEvents final.events=wgmmaControlEvents entry.events:=by
  induction trace with
  | empty=>rfl
  | @write count state tail bound access valid ih=>
    have projected : wgmmaControlEvents (RealMemory.writeResult (geometry p) thread state access).events=
        wgmmaControlEvents state.events:=by
      simp [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance,wgmmaControlEvents,Event.wgmmaControlOnly?]
    exact projected.trans ih

theorem exit_wgmma_control_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    wgmmaControlEvents (exitState p thread state).events=wgmmaControlEvents state.events:=by
  simp [exitState,MachineState.advance,wgmmaControlEvents,Event.wgmmaControlOnly?]

#print axioms loop_ready_wgmma_control_projection
#print axioms poll_wgmma_control_projection
#print axioms WaitTrace.wgmma_control_projection
#print axioms computed_controls_wgmma_control_projection
#print axioms ComputeSnapshot.wgmma_control_projection
#print axioms refill_dispatch_wgmma_control_projection
#print axioms RefillData.wgmma_control_projection
#print axioms IterationSnapshot.wgmma_control_projection
#print axioms StoreTrace.wgmma_control_projection
#print axioms exit_wgmma_control_projection
end HopperMatmul
