import Kernels.HopperMatmul.BulkIssueProjectionLoopProof
import Kernels.HopperMatmul.DescriptorBootstrapBulkIssuePrefixProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem complete_parameter_bulk_issue_projection (p : Params) (profile : MachineProfile)
    (thread : ThreadCoord (geometry p)) (O : Oracle) (steps : Nat)
    (complete : (runState p profile thread O steps).status=.exited) :
    ∀ count,count≤4 → bulkIssueEvents (runState p profile thread O count).events=[]:=by
  intro count bound
  induction count with
  | zero=>rfl
  | succ count ih=>
    let slot : ParameterSlot:=⟨count,by omega⟩
    have facts:=complete_parameter_prefix p profile thread O steps complete (count+1) bound
    obtain ⟨next,evaluation,runNext⟩:=facts.2.2.2.2 slot (by change count<count+1;omega)
    obtain ⟨value,encoded,size,answer,typed,encoding,nextEq⟩:=
      successful_parameter_load p thread (runState p profile thread O count) next slot O evaluation
    change runState p profile thread O (count+1)=next at runNext
    rw [runNext,nextEq,parameter_result_bulk_issue_projection,ih (by omega)]

theorem EntrySnapshot.consumer_bulk_issue_projection {p : Params} {profile : MachineProfile}
    {thread : ThreadCoord (geometry p)} {O : Oracle} (snapshot : EntrySnapshot p profile thread O)
    (steps : Nat) (complete : (runState p profile thread O steps).status=.exited)
    (consumer : producerFlag p thread=false) : bulkIssueEvents snapshot.ready.events=[]:=by
  change bulkIssueEvents (loopReady p thread snapshot.prefill).events=[]
  rw [loop_ready_bulk_issue_projection]
  have parameterClock:=(complete_parameter_prefix p profile thread O steps complete 4 (by decide)).2.2.2.1
  have data:=snapshot.prefillData
  rcases data with ⟨active,a0,b0,a1,da0,db0,da1,db1⟩ | ⟨inactive,equal⟩
  · rw [consumer] at active;cases active
  · rw [equal,prefill_entry_bulk_issue_projection p thread _,
      complete_parameter_bulk_issue_projection p profile thread O steps complete 4 (by decide)]

namespace DescriptorBootstrap
/-- Exact barrier projection at the real loop entry for every thread of the
existing diagnostic candidate. Producer endpoints come from the retained
four-transfer trace; consumers perform no initialization or transfer. -/
theorem ThreadExecutionEvidence.entry_bulk_issue_projection
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (answers : Witness.LoopAnswers) (tail : Oracle)
    (trace : ThreadExecutionEvidence profile thread (investigationOracle thread answers tail) (exitSteps thread)) :
    bulkIssueEvents trace.entry.events=
      if producerFlag params thread then diagnosticBulkIssuePrefix thread else []:=by
  have complete : (runState params profile thread (investigationOracle thread answers tail) (exitSteps thread)).status=.exited:=by
    rw [trace.completedRun];rfl
  obtain ⟨entry,_⟩:=complete_entry params profile thread (investigationOracle thread answers tail) (exitSteps thread) complete
  have sameEntry : entry.ready=trace.entry:=entry.readyRun.symm.trans trace.entryRun
  cases flag : producerFlag params thread
  · simp only [flag,Bool.false_eq_true,reduceIte]
    rw [←sameEntry]
    exact entry.consumer_bulk_issue_projection (exitSteps thread) complete flag
  · simp only [flag,reduceIte]
    rw [←sameEntry]
    change bulkIssueEvents (loopReady params thread entry.prefill).events=_
    rw [loop_ready_bulk_issue_projection]
    let suffix:=Witness.loopOracle params (producerFlag params thread) answers tail 2 0
    have oracleEq : investigationOracle thread answers tail=alternativePrefillOracle suffix:=by
      simp only [investigationOracle,alternativeThreadOracle,flag,reduceIte,suffix]
    obtain ⟨prefillTrace⟩:=alternative_prefill_trace_exists profile initial a b pre thread flag suffix
    have actualPrefill : runState params profile thread (alternativePrefillOracle suffix) 18=entry.prefill:=by
      simpa only [oracleEq,prefillSteps,flag,reduceIte] using entry.prefillRun
    have finalEq : prefillTrace.final=entry.prefill:=prefillTrace.finalRun.symm.trans actualPrefill
    rw [←finalEq]
    exact prefillTrace.bulk_issue_projection flag
end DescriptorBootstrap

#print axioms complete_parameter_bulk_issue_projection
#print axioms EntrySnapshot.consumer_bulk_issue_projection
#print axioms DescriptorBootstrap.ThreadExecutionEvidence.entry_bulk_issue_projection
end HopperMatmul
