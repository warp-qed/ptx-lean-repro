import Kernels.HopperMatmul.DescriptorBootstrapOwnedCompletionsProof
import Common.PTX.BulkIssueProjectionRules
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem parameter_result_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState)
    (slot : ParameterSlot) (value : Scalar) (encoded : EncodedScalar) (size : encoded.size=slotSize slot) :
    bulkIssueEvents (parameterResult p thread state slot value encoded size).events=bulkIssueEvents state.events:=by
  simp [parameterResult,MachineState.emitMemory,MachineState.advance,MachineState.write,
    bulkIssueEvents_append,bulkIssueEvents,Event.bulkIssueOnly?]

theorem parameter_prefix_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p))
    (arguments : ∀ slot,ParameterArgument slot) :
    ∀ count,count≤4 → bulkIssueEvents (parameterPrefix p thread arguments count).events=[]:=by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    have below : count<4:=by omega
    simp only [parameterPrefix,below,reduceDIte]
    rw [parameter_result_bulk_issue_projection,ih (by omega)]

theorem prefill_entry_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p)) (state : MachineState) :
    bulkIssueEvents (prefillEntry p thread state).events=bulkIssueEvents state.events:=by
  cases flag : producerFlag p thread <;>
    simp [prefillEntry,afterFirstBarrier,firstBarrierState,publishedInit,initialized,initResult,
      afterProducerGuard,afterProducerCompare,afterThreadIndex,flag,
      MachineState.emitKinds,MachineState.advance,MachineState.write,
      bulkIssueEvents_append,bulkIssueEvents,Event.bulkIssueOnly?]

theorem prefill_start_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p)) :
    bulkIssueEvents (Witness.prefillStart p thread).events=[]:=by
  change bulkIssueEvents (prefillEntry p thread (parameterPrefix p thread (parameterArguments p) 4)).events=_
  rw [prefill_entry_bulk_issue_projection,
    parameter_prefix_bulk_issue_projection p thread (parameterArguments p) 4 (by decide)]

theorem expect_bulk_issue_projection (p : Params) (thread : ThreadCoord (geometry p)) (stage : Fin 2) (state : MachineState) :
    bulkIssueEvents (expectResult p thread stage state).events=bulkIssueEvents state.events:=by
  simp [expectResult,MachineState.advance,bulkIssueEvents_append,bulkIssueEvents,Event.bulkIssueOnly?]

/-- The actual initial call's exact mbarrier-owned issue inventory. -/
theorem TmaTransfer.initial_bulk_issue_projection {p : Params} {thread : ThreadCoord (geometry p)} {O : Oracle}
    (state next : MachineState) (stage role : Fin 2)
    (transfer : TmaTransfer p thread O (initialTmaSpec stage role) state next)
    (map : TensorMap2D) (known : MachineState.readTensorMap2D O state.query=.ok map) :
    bulkIssueEvents next.events=bulkIssueEvents state.events++
      [⟨.program ⟨(geometry p).threadId thread,state.instruction,0,0⟩,
        .asyncIssue ⟨⟨(geometry p).threadId thread,state.instruction,0⟩,
          .mbarrier (objectAddress p thread stage) map.transferBytes⟩⟩]:=by
  obtain ⟨actual,barrier,mapRead,address,events⟩:=MachineState.evalTma2D_bulk_issue_projection state next
    (geometry p) thread (memory p) O (initialTmaSpec stage role) transfer.evaluation
  obtain ⟨descriptorAddress,firstDataQuery,pointer,input⟩:=mapRead
  have ordinary:=(MachineState.readTensorMapInput_ordinary_success (memory p)
    ((geometry p).threadId thread) O state.query .generic descriptorAddress actual firstDataQuery
      (by rfl) input).1
  have mapEq:=Except.ok.inj (ordinary.symm.trans known)
  subst actual
  have barrierEq:=Except.ok.inj (address.symm.trans (initial_tma_completion_address p thread state stage role map))
  subst barrier
  exact events

#print axioms parameter_result_bulk_issue_projection
#print axioms parameter_prefix_bulk_issue_projection
#print axioms prefill_entry_bulk_issue_projection
#print axioms prefill_start_bulk_issue_projection
#print axioms expect_bulk_issue_projection
#print axioms TmaTransfer.initial_bulk_issue_projection
end HopperMatmul
