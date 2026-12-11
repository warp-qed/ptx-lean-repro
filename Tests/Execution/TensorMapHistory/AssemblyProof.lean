import Tests.Execution.TensorMapHistory.CauseOrderProof
import Tests.Execution.TensorMapHistory.BulkCompletionProof
namespace PTX.Model.Tests.TensorMapHistory
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
attribute [local irreducible] history

/-- All original nonmemory/protocol fields use the same chosen witness and
actual history. The memory field is an explicit remaining PROOF obligation,
not a Kernel Pre/admission assumption or a completed consistency certificate. -/
theorem history_constraints_of_memory (profile : MachineProfile) (first second : BitVec 64)
    (memory : (historyGraph profile first second).toByteGraph.MemoryAxioms
      (historyGraph profile first second).po
      ((historyWitness profile first second).cause (.stream (history profile first second) memoryPlan))) :
    CandidateConstraints (.stream (history profile first second) memoryPlan)
      (historyWitness profile first second) := by
  let w:=historyWitness profile first second
  have collectives:=actual_collective_protocols w profile first second
  refine {
    hardwarePlacement:=actual_hardware_placement w profile first second
    faultFree:=actual_fault_free profile first second
    ownership:=actual_event_ownership w profile first second
    programPoints:=actual_unique_program_points w profile first second
    asyncIdentities:=actual_async_identity_rules w profile first second
    asyncSlots:=actual_unique_async_origins w profile first second
    readsFromEndpoints:=history_rf_endpoints profile first second
    coherenceEndpoints:=history_co_endpoints profile first second
    scStructure:=history_sc_structure profile first second
    proxyFenceForms:=actual_proxy_fence_forms w profile first second
    fullBarrierArrivals:=actual_barrier_arrivals w profile first second
    fullBarrierReturns:=actual_barrier_returns w profile first second
    barriers:=?_
    mbarriers:=actual_control_protocol w profile first second
    mbarrierSerialization:=history_mbarrier_serialization profile first second
    bulkCompletion:=actual_bulk_completion_protocol w profile first second
    copyMBarrierCompletion:=actual_copy_mbarrier_protocol w profile first second
    shuffles:=?_
    mma:=?_
    ldMatrix:=?_
    wgmma:=?_
    memory:=memory }
  · intro snapshot member;exact (collectives snapshot member).1
  · intro snapshot member;exact (collectives snapshot member).2.1
  · intro snapshot member;exact (collectives snapshot member).2.2.1
  · intro snapshot member;exact (collectives snapshot member).2.2.2.1
  · intro snapshot member;exact (collectives snapshot member).2.2.2.2

#print axioms history_constraints_of_memory
end PTX.Model.Tests.TensorMapHistory
