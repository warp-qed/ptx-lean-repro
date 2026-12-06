import Kernels.HopperMatmul.DescriptorBootstrapOriginalProtocolsProof
import Kernels.HopperMatmul.DescriptorBootstrapCopyMBarrierProtocolProof
import Kernels.HopperMatmul.SourceSlotIdentityGraphProof
import Common.PTX.Consistency
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768
section Actual
variable (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail)
include pre two same

/-- All ORIGINAL twenty-two fields on the SAME actual execution and SAME
relation/matching witness. This checks our reconstructed model's acceptance;
it does not assert paper/ISA correspondence, UB freedom or a product Post. -/
theorem investigation_original_candidate_constraints : CandidateConstraints e (diagnosticHistoryWitness e):=by
  have complete : e.execution.Complete:=by
    rw [same]
    exact (investigation_execution_complete profile initial a b pre answers two tail).1
  have protocols:=investigation_original_causality_protocols profile initial a b pre answers two tail e same
  refine {
    hardwarePlacement:=graph_source_placement_rules params profile initial e complete (diagnosticHistoryWitness e)
    faultFree:=e.execution.complete_faultFree complete
    ownership:=graph_source_event_ownership params profile initial e complete (diagnosticHistoryWitness e)
    programPoints:=protocols.programPoints
    asyncIdentities:=protocols.asyncIdentities
    asyncSlots:=graph_source_unique_async_origins params profile initial e complete (diagnosticHistoryWitness e)
    readsFromEndpoints:=diagnosticWitness_rf_endpoints e _
    coherenceEndpoints:=diagnosticWitness_co_endpoints e _
    scStructure:=protocols.scStructure
    proxyFenceForms:=graph_source_proxy_fence_forms params profile initial e complete (diagnosticHistoryWitness e)
    fullBarrierArrivals:=diagnosticWitness_full_arrivals profile initial a b pre answers two tail e same _
    fullBarrierReturns:=diagnosticWitness_full_returns profile initial a b pre answers two tail e same _
    barriers:=protocols.barriers
    mbarriers:=protocols.mbarriers
    mbarrierSerialization:=protocols.mbarrierSerialization
    bulkCompletion:=protocols.bulkCompletion
    copyMBarrierCompletion:=investigation_copy_mbarrier_protocol profile initial a b pre answers two tail e same (diagnosticHistoryWitness e)
    shuffles:=graph_source_shuffle_rules params profile initial e complete (diagnosticHistoryWitness e)
    mma:=graph_source_mma_rules params profile initial e complete (diagnosticHistoryWitness e)
    ldMatrix:=graph_source_ldmatrix_rules params profile initial e complete (diagnosticHistoryWitness e)
    wgmma:=protocols.wgmma
    memory:=investigation_actual_memory_axioms profile initial a b pre answers two tail e same }

/-- Unified acceptance in the CURRENT reconstructed model. It includes
source admission and every existing component field without strengthening
Pre, choosing a scheduler or assuming the numerical result rule. -/
theorem investigation_actual_consistent : Consistent e:=
  ⟨HopperMatmul.kernel_admitted params profile initial,
    ⟨diagnosticHistoryWitness e,investigation_original_candidate_constraints profile initial a b pre answers two tail e same⟩⟩

theorem investigation_actual_consistent_complete : Consistent e ∧ e.execution.Complete:=by
  refine ⟨investigation_actual_consistent profile initial a b pre answers two tail e same,?_⟩
  rw [same]
  exact (investigation_execution_complete profile initial a b pre answers two tail).1
end Actual
#print axioms investigation_original_candidate_constraints
#print axioms investigation_actual_consistent
#print axioms investigation_actual_consistent_complete
end HopperMatmul.DescriptorBootstrap
