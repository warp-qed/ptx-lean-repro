import Kernels.HopperMatmul.BulkIssueProjectionEntryProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticThreadCopyIssueEvent (thread : ThreadCoord (geometry params)) (stage role : Fin 2) : Event SymbolicByte:=
  ⟨.program ⟨(geometry params).threadId thread,diagnosticCopyClock stage role,0,0⟩,
    .asyncIssue ⟨⟨(geometry params).threadId thread,diagnosticCopyClock stage role,0⟩,
      .mbarrier (objectAddress params thread stage) (diagnosticTransferBytes role)⟩⟩

def diagnosticBulkIssuePrefix (thread : ThreadCoord (geometry params)) : List (Event SymbolicByte):=
  [diagnosticThreadCopyIssueEvent thread 0 0,diagnosticThreadCopyIssueEvent thread 0 1,
   diagnosticThreadCopyIssueEvent thread 1 0,diagnosticThreadCopyIssueEvent thread 1 1]

/-- All mbarrier-owned issues in the actual four-transfer prefill. This inventory adds no causal edge. -/
theorem AlternativePrefillTrace.bulk_issue_projection {profile : MachineProfile}
    {thread : ThreadCoord (geometry params)} {tail : Oracle}
    (trace : AlternativePrefillTrace profile thread tail) (producer : producerFlag params thread=true) :
    bulkIssueEvents trace.final.events=diagnosticBulkIssuePrefix thread:=by
  have known (stage role : Fin 2) :
      MachineState.readTensorMap2D (alternativePrefillOracle tail) (trace.source stage role).query=
        .ok (alternativeMap role):=by
    rw [trace.source_query]
    simp only [MachineState.readTensorMap2D,alternative_prefill_map]
  have a0:=trace.dataA0.initial_bulk_issue_projection _ _ 0 0 (alternativeMap 0) (known 0 0)
  have b0:=trace.dataB0.initial_bulk_issue_projection _ _ 0 1 (alternativeMap 1) (known 0 1)
  have a1:=trace.dataA1.initial_bulk_issue_projection _ _ 1 0 (alternativeMap 0) (known 1 0)
  have b1:=trace.dataB1.initial_bulk_issue_projection _ _ 1 1 (alternativeMap 1) (known 1 1)
  have startClock : (Witness.prefillStart params thread).instruction=13:=by
    have clock:=trace.clockA0
    change (Witness.prefillStart params thread).instruction+1=14 at clock
    omega
  have middleClock : trace.b0.instruction=16:=by
    have clock:=trace.clockA1
    change trace.b0.instruction+1=17 at clock
    omega
  rw [b1,a1,expect_bulk_issue_projection,b0,a0,expect_bulk_issue_projection,
    prefill_start_bulk_issue_projection]
  simp only [trace.clockA0,trace.clockB0,trace.clockA1,trace.clockB1,alternative_transfer_bytes,List.nil_append]
  rfl

#print axioms AlternativePrefillTrace.bulk_issue_projection
end HopperMatmul.DescriptorBootstrap
