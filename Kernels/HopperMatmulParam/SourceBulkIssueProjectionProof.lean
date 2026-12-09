import Common.Proof.Execution.Collectives.BulkIssueProjectionRules
import Kernels.HopperMatmulParam.SourceTmaCompletionProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem fixed_entry_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p)) :
    bulkIssueEvents (fixedEntry p thread).events=[] := by
  simp [fixedEntry,descriptorEntry,descriptorParameterResult,scalarParameterResult,
    MachineState.emitMemory,MachineState.advance,MachineState.write,MachineState.initial,
    bulkIssueEvents,Event.bulkIssueOnly?]

theorem prefill_entry_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) :
    bulkIssueEvents (prefillEntry p thread state).events=bulkIssueEvents state.events := by
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
      afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.advance,MachineState.write,
      bulkIssueEvents_append,bulkIssueEvents,Event.bulkIssueOnly?]

theorem expect_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p))
    (stage : Fin 2) (state : MachineState) :
    bulkIssueEvents (expectResult p thread stage state).events=bulkIssueEvents state.events := by
  simp [expectResult,MachineState.advance,bulkIssueEvents_append,bulkIssueEvents,Event.bulkIssueOnly?]

/-- Exhaustive actual transfer projection, with descriptor bytes read from
the immutable launch image. The ordinary data Oracle remains arbitrary. -/
theorem TmaTransfer.fixed_bulk_issue_projection
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (spec : Tma2DInstruction) (state next : MachineState)
    (transfer : TmaTransfer p initial thread O spec state next) (role : Fin 2)
    (known : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))) :
    ∃ barrier,
      state.mbarrierAddress (geometry p) thread (memory p initial)
        ⟨spec.barrierSpace,spec.barrier,.release,.cluster,
          .completeTx (.immediate (.bits 32 (BitVec.ofNat 32 (inputMap p role).transferBytes)))⟩=.ok barrier ∧
      bulkIssueEvents next.events=bulkIssueEvents state.events++
        [⟨.program ⟨(geometry p).threadId thread,state.instruction,0,0⟩,
          .asyncIssue ⟨⟨(geometry p).threadId thread,state.instruction,0⟩,
            .mbarrier barrier (roleTransferBytes role)⟩⟩] := by
  obtain ⟨map,barrier,⟨address,query,pointer,input⟩,object,events⟩:=
    MachineState.evalTma2D_bulk_issue_projection state next (geometry p) thread
      (memory p initial) O spec transfer.evaluation
  have addressEq:=Except.ok.inj (pointer.symm.trans known)
  subst address
  have fixed:=fixed_descriptor_input p initial a b pre thread O state.query role
  have pairEq:=Except.ok.inj (input.symm.trans fixed)
  have mapEq:=congrArg Prod.fst pairEq
  dsimp only at mapEq
  subst map
  exact ⟨barrier,object,by simpa only [input_map_transfer_bytes] using events⟩

theorem TmaTransfer.initial_bulk_issue_projection
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (state next : MachineState) (stage role : Fin 2)
    (transfer : TmaTransfer p initial thread O (initialTmaSpec stage role) state next)
    (known : state.memoryPointer (geometry p) thread (initialTmaSpec stage role).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val))) :
    bulkIssueEvents next.events=bulkIssueEvents state.events++
      [⟨.program ⟨(geometry p).threadId thread,state.instruction,0,0⟩,
        .asyncIssue ⟨⟨(geometry p).threadId thread,state.instruction,0⟩,
          .mbarrier (objectAddress p thread stage) (roleTransferBytes role)⟩⟩] := by
  obtain ⟨barrier,object,events⟩:=transfer.fixed_bulk_issue_projection a b pre _ state next role known
  have expected:=initial_tma_completion_address p initial thread state stage role (inputMap p role)
  have equal:=Except.ok.inj (object.symm.trans expected)
  subst barrier
  exact events

theorem TmaTransfer.refill_bulk_issue_projection
    {p : Params} {initial : InitialMemory} {thread : ThreadCoord (geometry p)} {O : Oracle}
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (state next : MachineState) (counter : BitVec 32) (role : Fin 2)
    (transfer : TmaTransfer p initial thread O (refillTmaSpec role) state next)
    (known : state.memoryPointer (geometry p) thread (refillTmaSpec role).tensorMap=
      .ok (p.parameterWindow.base+BitVec.ofNat 64 (128*role.val)))
    (register : state.registers 13=some (.bits 32 (barrierWord counter))) :
    bulkIssueEvents next.events=bulkIssueEvents state.events++
      [⟨.program ⟨(geometry p).threadId thread,state.instruction,0,0⟩,
        .asyncIssue ⟨⟨(geometry p).threadId thread,state.instruction,0⟩,
          .mbarrier (objectAddress p thread (stageIndex counter)) (roleTransferBytes role)⟩⟩] := by
  obtain ⟨barrier,object,events⟩:=transfer.fixed_bulk_issue_projection a b pre _ state next role known
  have expected:=refill_tma_completion_address p initial thread state counter role (inputMap p role) register
  have equal:=Except.ok.inj (object.symm.trans expected)
  subst barrier
  exact events

#print axioms fixed_entry_bulk_issue_projection
#print axioms TmaTransfer.fixed_bulk_issue_projection
#print axioms TmaTransfer.initial_bulk_issue_projection
#print axioms TmaTransfer.refill_bulk_issue_projection
end HopperMatmulParam
