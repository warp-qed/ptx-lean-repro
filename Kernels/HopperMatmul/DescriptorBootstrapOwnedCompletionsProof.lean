import Kernels.HopperMatmul.DescriptorBootstrapPrefillTraceProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

def diagnosticTransferBytes (role : Fin 2) : Nat:=if role.val=0 then 2240 else 64

theorem alternative_transfer_bytes (role : Fin 2) :
    (alternativeMap role).transferBytes=diagnosticTransferBytes role:=by
  fin_cases role <;> decide

def diagnosticCopyClock (stage role : Fin 2) : Nat:=14+3*stage.val+role.val

def diagnosticCompleteEvent (stage role : Fin 2) : Event SymbolicByte:=
  ⟨.asynchronous ((geometry params).threadId (coord params 0)) (diagnosticCopyClock stage role) 0 (2*elementCount role+1),
    .mbarrier ⟨objectAddress params (coord params 0) stage,.release,.cluster,
      .update (.completeTx (diagnosticTransferBytes role)) none⟩⟩

def diagnosticCopyIssueEvent (stage role : Fin 2) : Event SymbolicByte:=
  ⟨.program ⟨(geometry params).threadId (coord params 0),diagnosticCopyClock stage role,0,0⟩,
    .asyncIssue ⟨⟨(geometry params).threadId (coord params 0),diagnosticCopyClock stage role,0⟩,
      .mbarrier (objectAddress params (coord params 0) stage) (diagnosticTransferBytes role)⟩⟩

section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre same

/-- All four original producer transfers are retained in the SAME complete
candidate graph, including the alternative descriptor values, exact dynamic
clock, and evaluator post-state. No memory or protocol assumption is used. -/
theorem investigation_prefill_transfer_sources (stage role : Fin 2) :
    ∃ state next,TmaTransfer params (coord params 0) (e.execution.oracle (coord params 0))
        (initialTmaSpec stage role) state next ∧
      MachineState.readTensorMap2D (e.execution.oracle (coord params 0)) state.query=.ok (alternativeMap role) ∧
      state.instruction=diagnosticCopyClock stage role ∧
      next.events⊆e.execution.threadEvents (coord params 0):=by
  let thread:=coord params 0
  have producer : producerFlag params thread=true:=by decide
  let suffix:=Witness.loopOracle params (producerFlag params thread) (answers thread) (tail thread) 2 0
  have oracleEq : e.execution.oracle thread=alternativePrefillOracle suffix:=by
    rw [same]
    simp only [execution,investigationOracle,alternativeThreadOracle,producer,reduceIte,suffix]
  have stepsEq : e.execution.steps thread=exitSteps thread:=by rw [same];rfl
  obtain ⟨trace⟩:=alternative_prefill_trace_exists profile initial a b pre thread producer suffix
  refine ⟨trace.source stage role,trace.next stage role,?_,?_,trace.source_clock stage role,?_⟩
  · rw [oracleEq]
    exact trace.transfer stage role
  · rw [oracleEq,trace.source_query]
    simp only [MachineState.readTensorMap2D,alternative_prefill_map]
  · intro event member
    have prefixMember:=trace.next_events_subset stage role member
    rw [←trace.finalRun] at prefixMember
    change event∈(runState params profile thread (e.execution.oracle thread) (e.execution.steps thread)).events
    rw [oracleEq,stepsEq]
    exact MachineState.run_event_mem_of_le program (geometry params) thread profile (memory params)
      (alternativePrefillOracle suffix) source_admitted 18 (exitSteps thread)
      (by simp [exitSteps,producer]) event prefixMember

/-- The actual own completion endpoints for EVERY stage and role. Their
existence/count provenance is separate from bulk uniqueness/enrollment and
opaque mbarrier-history validity, which are not asserted here. -/
theorem investigation_owned_prefill_completions (w : ConsistencyWitness) (stage role : Fin 2) :
    ∃ issue complete,
      (w.graph e).event? issue=some (diagnosticCopyIssueEvent stage role) ∧
      (w.graph e).event? complete=some (diagnosticCompleteEvent stage role) ∧
      (w.graph e).bulkCompleteTxOf issue complete:=by
  obtain ⟨state,next,transfer,knownMap,clock,inThread⟩:=
    investigation_prefill_transfer_sources profile initial a b pre answers tail e same stage role
  obtain ⟨barrier,issue,complete,address,issueHere,completeHere,own⟩:=
    transfer.own_completion_in_same_graph e w (coord params 0) state next (initialTmaSpec stage role)
      (alternativeMap role) knownMap inThread
  have barrierEq:=Except.ok.inj (address.symm.trans
    (initial_tma_completion_address params (coord params 0) state stage role _))
  subst barrier
  refine ⟨issue,complete,?_,?_,own⟩
  · simpa only [diagnosticCopyIssueEvent,clock,alternative_transfer_bytes] using issueHere
  · simpa only [diagnosticCompleteEvent,clock,alternative_transfer_bytes,alternative_elements] using completeHere
end Actual
#print axioms alternative_transfer_bytes
#print axioms investigation_prefill_transfer_sources
#print axioms investigation_owned_prefill_completions
end HopperMatmul.DescriptorBootstrap
