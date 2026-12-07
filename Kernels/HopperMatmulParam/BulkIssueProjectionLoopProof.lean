import Kernels.HopperMatmulParam.SourceBulkIssueProjectionProof
import Kernels.HopperMatmulParam.SourceControlLogProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem loop_ready_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    bulkIssueEvents (loopReady p thread state).events=bulkIssueEvents state.events:=by
  have frame:=(loop_init_frame state 5 (by decide)).2.2.2.2
  simp [loopReady,MachineState.emitKinds,MachineState.advance,bulkIssueEvents,Event.bulkIssueOnly?,frame]

theorem poll_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p))
    (counter : BitVec 32) (success : Bool) (state : MachineState) :
    bulkIssueEvents (pollResult p thread counter success state).events=bulkIssueEvents state.events:=by
  cases success <;> simp [pollResult,waitResult,MachineState.advance,MachineState.write,
    bulkIssueEvents,Event.bulkIssueOnly?]

theorem WaitTrace.bulk_issue_projection {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {counter : BitVec 32} {entry final : MachineState} {count : Nat}
    (trace : WaitTrace p thread O counter entry count final) :
    bulkIssueEvents final.events=bulkIssueEvents entry.events:=by
  induction trace with
  | success state answer=>exact poll_bulk_issue_projection p thread counter true state
  | retry state count final answer tail ih=>
    exact ih.trans (poll_bulk_issue_projection p thread counter false state)

theorem computed_controls_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    bulkIssueEvents (computedState p thread state).events=bulkIssueEvents state.events:=by
  simp [computedState,afterMultiplyBarrier,afterWaitGroup,afterCommit,MachineState.emitKinds,MachineState.advance,
    bulkIssueEvents,Event.bulkIssueOnly?]

theorem ComputeSnapshot.bulk_issue_projection {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    {counter : BitVec 32} {entry : MachineState} (snapshot : ComputeSnapshot p initial thread O counter entry) :
    bulkIssueEvents snapshot.final.events=bulkIssueEvents entry.events:=by
  have stage:=(stage_frame counter entry 8 (by decide)).2.2.2.2
  have input:=(descriptor_frame counter snapshot.waited 5 (by decide)).2.2.2.2
  change bulkIssueEvents (computedState p thread snapshot.issued).events=_
  rw [computed_controls_bulk_issue_projection,
    snapshot.data.bulk_issue_projection _ _ (geometry p) thread (memory p initial) O snapshot.valid,
    input,snapshot.trace.bulk_issue_projection,stage]

theorem iteration_bulk_issue_projection_inactive {p : Params} {initial : InitialMemory} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} {index : Nat}
    {counter tripCount : BitVec 32} {producer : Bool} {entry : MachineState}
    (snapshot : IterationSnapshot p initial profile thread O index counter tripCount producer entry)
    (inactive : (refillFlag counter tripCount && producer)=false) :
    bulkIssueEvents snapshot.final.events=bulkIssueEvents entry.events:=by
  have refillEvents : snapshot.refilled.events=snapshot.computed.final.events:=by
    have data:=snapshot.refillData
    rcases data with ⟨active,first,second,firstEq,da,db⟩ | ⟨disabled,finalEq⟩
    · rw [inactive] at active;cases active
    · rw [finalEq]
      cases flag : refillFlag counter tripCount <;> cases producer <;>
        simp [refillDispatch,refillCoordinate,refillProducerBranch,refillRangeBranch,
          refillCompare,refillAdd,flag,MachineState.advance,MachineState.write]
  have finalEvents : snapshot.final.events=snapshot.refilled.events:=by
    cases flag : loopFlag counter tripCount <;>
      simp [IterationSnapshot.final,loopBackedge,loopCompare,loopIncrement,flag,
        MachineState.advance,MachineState.write]
  rw [finalEvents,refillEvents]
  exact snapshot.computed.bulk_issue_projection

theorem StoreTrace.bulk_issue_projection {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)}
    {pointer : BitVec 64} {values : Fin 4 → ℝ} {entry final : MachineState} {count : Nat}
    (trace : StoreTrace p initial thread pointer values entry count final) :
    bulkIssueEvents final.events=bulkIssueEvents entry.events:=by
  induction trace with
  | empty=>rfl
  | @write count state tail bound access valid ih=>
    have projected : bulkIssueEvents (RealMemory.writeResult (geometry p) thread state access).events=
        bulkIssueEvents state.events:=by
      simp [RealMemory.writeResult,MachineState.emitMemory,MachineState.advance,bulkIssueEvents,Event.bulkIssueOnly?]
    exact projected.trans ih

theorem exit_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    bulkIssueEvents (exitState p thread state).events=bulkIssueEvents state.events:=by
  simp [exitState,MachineState.advance,bulkIssueEvents,Event.bulkIssueOnly?]

#print axioms loop_ready_bulk_issue_projection
#print axioms poll_bulk_issue_projection
#print axioms WaitTrace.bulk_issue_projection
#print axioms computed_controls_bulk_issue_projection
#print axioms ComputeSnapshot.bulk_issue_projection
#print axioms iteration_bulk_issue_projection_inactive
#print axioms StoreTrace.bulk_issue_projection
#print axioms exit_bulk_issue_projection
end HopperMatmulParam
