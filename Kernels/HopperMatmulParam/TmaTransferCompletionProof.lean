import Kernels.HopperMatmulParam.FixedTransferInputProof
import Kernels.HopperMatmulParam.TensorMapProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Locate both endpoints emitted by the same actual evaluator in the
caller's fixed graph. This records identity/count provenance only: no phase
enrollment, visibility, issue-to-control BC, or expected Oracle is assumed. -/
theorem TmaTransfer.own_completion_in_same_graph
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (state next : MachineState)
    (spec : Tma2DInstruction)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) spec state next)
    (map : TensorMap2D)
    (knownMap : ∃ descriptorAddress firstDataQuery,
      state.memoryPointer (geometry p) thread spec.tensorMap=.ok descriptorAddress ∧
      MachineState.readTensorMapInput (memory p initial) ((geometry p).threadId thread)
        (e.execution.oracle thread) state.query .generic descriptorAddress=.ok (map,firstDataQuery))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    ∃ (barrier : ByteAddress) (issue complete : Nat),
      state.mbarrierAddress (geometry p) thread (memory p initial)
        ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
          .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 map.transferBytes)))⟩=.ok barrier ∧
      (w.graph e).event? issue=some
        ⟨.program ⟨(geometry p).threadId thread,state.instruction,0,0⟩,
          .asyncIssue ⟨⟨(geometry p).threadId thread,state.instruction,0⟩,
            .mbarrier barrier map.transferBytes⟩⟩ ∧
      (w.graph e).event? complete=some
        ⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*map.elements+1),
          .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩ ∧
      (w.graph e).bulkCompleteTxOf issue complete := by
  obtain ⟨actualMap,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    ⟨descriptorAddress,pointer,mapRead⟩,xRead,yRead,destinationRead,barrierRead,descriptorRead,elements,events,nextQuery⟩:=transfer.data
  obtain ⟨knownAddress,knownQuery,knownPointer,knownRead⟩:=knownMap
  have addressEq:=Except.ok.inj (pointer.symm.trans knownPointer)
  subst knownAddress
  have samePair:=Except.ok.inj (mapRead.symm.trans knownRead)
  have same : actualMap=map:=congrArg Prod.fst samePair
  subst actualMap
  let issueEvent : Event SymbolicByte:=
    ⟨.program ⟨(geometry p).threadId thread,state.instruction,0,0⟩,
      .asyncIssue ⟨⟨(geometry p).threadId thread,state.instruction,0⟩,
        .mbarrier barrier map.transferBytes⟩⟩
  let completeEvent : Event SymbolicByte:=
    ⟨.asynchronous ((geometry p).threadId thread) state.instruction 0 (2*map.elements+1),
      .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩
  have issueMember : issueEvent∈next.events:=by rw [events];simp [issueEvent,tma2DEvents]
  have completeMember : completeEvent∈next.events:=by
    rw [events]
    exact List.mem_append_right _ (tma2DEvents_complete_tx_mem _ _ _ _ _ _)
  have observedMember : ∀ event,event∈next.events → event∈e.events:=by
    intro event member
    have raw : event∈e.execution.events:=(e.execution.event_mem event).mpr ⟨thread,inThread member⟩
    simp only [ObservedExecution.events]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ raw))
  obtain ⟨issue,issueHere⟩:=List.mem_iff_getElem?.mp (observedMember issueEvent issueMember)
  obtain ⟨complete,completeHere⟩:=List.mem_iff_getElem?.mp (observedMember completeEvent completeMember)
  change (w.graph e).event? issue=some issueEvent at issueHere
  change (w.graph e).event? complete=some completeEvent at completeHere
  have issueRecord : (w.graph e).asyncIssue? issue=some
      (⟨(geometry p).threadId thread,state.instruction,0,0⟩,
        ⟨⟨(geometry p).threadId thread,state.instruction,0⟩,.mbarrier barrier map.transferBytes⟩):=by
    simp only [ExecutionGraph.asyncIssue?,issueHere,issueEvent]
  have completeRecord : (w.graph e).mbarrier? complete=some
      ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩:=by
    simp only [ExecutionGraph.mbarrier?,completeHere,completeEvent]
  refine ⟨barrier,issue,complete,barrierRead,issueHere,completeHere,?_⟩
  exact ⟨_,_,barrier,map.transferBytes,_,issueRecord,rfl,
    ⟨_,_,completeEvent,issueRecord,completeHere,rfl⟩,completeRecord,rfl,rfl,rfl,rfl⟩

/-- In the existing component assembly no independent completion may replace
the real evaluator's completion event. This is uniqueness on the SAME graph
and witness, not an ordering or phase theorem. -/
theorem TmaTransfer.own_completion_unique
    {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (issue complete : Nat) (own : (w.graph e).bulkCompleteTxOf issue complete) :
    ∀ other,(w.graph e).bulkCompleteTxOf issue other → other=complete := by
  intro other otherOwn
  exact constraints.bulkCompletion.unique issue other complete otherOwn own

#print axioms TmaTransfer.own_completion_in_same_graph
#print axioms TmaTransfer.own_completion_unique
end HopperMatmulParam
