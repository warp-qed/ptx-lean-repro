import Kernels.HopperMatmul.DescriptorBootstrapBulkIssueEntryProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticThreadBulkIssueEvents (thread : ThreadCoord (geometry params)) : List (Event SymbolicByte):=
  if producerFlag params thread then diagnosticBulkIssuePrefix thread else []

/-- Exact complete-thread inventory of mbarrier-owned issues. Both actual iterations have inactive refills, and WGMMA uses its own group domain. -/
theorem ThreadExecutionEvidence.bulk_issue_points
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (thread : ThreadCoord (geometry params)) (answers : Witness.LoopAnswers) (tail : Oracle)
    (trace : ThreadExecutionEvidence profile thread (investigationOracle thread answers tail) (exitSteps thread)) :
    bulkIssueEvents (runState params profile thread (investigationOracle thread answers tail) (exitSteps thread)).events=
      diagnosticThreadBulkIssueEvents thread:=by
  have address:=(output_frame (threadWord params thread) params.c trace.second.final 9 (by decide)).2.2.2.2
  have inactive : ∀ producer : Bool,
      (refillFlag 0 params.slices && producer)=false ∧
      (refillFlag 1 params.slices && producer)=false:=by decide
  rw [trace.completedRun]
  change bulkIssueEvents (exitState params thread trace.output.written).events=_
  rw [exit_bulk_issue_projection,trace.output.trace.bulk_issue_projection,address,
    iteration_bulk_issue_projection_inactive trace.second (inactive _).2,
    iteration_bulk_issue_projection_inactive trace.first (inactive _).1,
    trace.entry_bulk_issue_projection profile initial a b pre thread answers tail]
  simp [diagnosticThreadBulkIssueEvents,waitClock,List.append_assoc,Nat.add_assoc]

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same
theorem investigation_thread_bulk_issue_events (thread : ThreadCoord (geometry params)) :
    bulkIssueEvents (e.execution.finalState thread).events=diagnosticThreadBulkIssueEvents thread:=by
  obtain ⟨trace⟩:=investigation_thread_evidence_exists profile initial a b pre thread (answers thread) (two thread) (tail thread)
  rw [same]
  exact trace.bulk_issue_points profile initial a b pre thread (answers thread) (tail thread)
end Actual

#print axioms ThreadExecutionEvidence.bulk_issue_points
#print axioms investigation_thread_bulk_issue_events
end HopperMatmul.DescriptorBootstrap
