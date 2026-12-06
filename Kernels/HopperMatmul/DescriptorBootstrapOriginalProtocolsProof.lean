import Kernels.HopperMatmul.AdmissionProof
import Kernels.HopperMatmul.DescriptorBootstrapWgmmaControlProtocolProof
import Kernels.HopperMatmul.DescriptorBootstrapBulkCompletionProtocolProof
import Common.PTX.CausalityOrderingEvidence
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

/-- The source-order argument uses only independently checked ORIGINAL
causal protocols and WGMMA group rules. The memory and numerical result
rules are absent, so they cannot be assumed when establishing their guard. -/
theorem investigation_causality_ordering_evidence :
    CausalityOrderingEvidence e (diagnosticHistoryWitness e):=by
  obtain ⟨points,identities,sc,barriers,mbarriers,serialization,bulk⟩:=
    investigation_seven_protocol_fields profile initial a b pre answers two tail e same
  exact ⟨points,identities,sc,barriers,mbarriers,serialization,bulk,
    investigation_same_witness_wgmma_groups profile initial a b pre answers two tail e same⟩

/-- A derived failure of the actual global memory guard. This is still not
full22 acceptance, Consistent, a Post result or a valid model counterexample. -/
theorem investigation_actual_noMixed_failure :
    ¬((diagnosticHistoryWitness e).graph e).toByteGraph.noMixedSizeRace
      ((diagnosticHistoryWitness e).graph e).po ((diagnosticHistoryWitness e).cause e):=
  investigation_noMixed_failure_without_memory profile initial a b pre answers two tail e same
    (diagnosticHistoryWitness e)
    (investigation_causality_ordering_evidence profile initial a b pre answers two tail e same) (HopperMatmul.kernel_admitted params profile initial)

/-- The ORIGINAL guarded result predicate is checked AFTER its actual guard
is proved false, without assuming any numerical result law in that proof.
No extra result equality or undefined-behavior assumption is added. -/
theorem investigation_actual_wgmma_result :
    ((diagnosticHistoryWitness e).graph e).WgmmaResultRule e.execution (diagnosticHistoryWitness e).wgmma
      ((diagnosticHistoryWitness e).cause e):=by
  intro operation point n record group found matched synchronized
  exact False.elim ((investigation_actual_noMixed_failure profile initial a b pre answers two tail e same) synchronized.1)

/-- All three ORIGINAL WgmmaProtocol fields on the SAME fixed witness,
without a circular numerical-result premise in the source-order argument. -/
theorem investigation_actual_wgmma_protocol :
    ((diagnosticHistoryWitness e).graph e).WgmmaProtocol e.execution (diagnosticHistoryWitness e).wgmma
      (diagnosticHistoryWitness e).wgmmaControls ((diagnosticHistoryWitness e).cause e):=
  ⟨investigation_same_witness_wgmma_groups profile initial a b pre answers two tail e same,
   investigation_same_witness_wgmma_controls profile initial a b pre answers two tail e same,
   investigation_actual_wgmma_result profile initial a b pre answers two tail e same⟩

/-- Exactly the ORIGINAL eight-field record. Other CandidateConstraints
fields still must be assembled before Consistent. Static launch admission is independently proved from this actual source. -/
theorem investigation_original_causality_protocols :
    CausalityProtocolEvidence e (diagnosticHistoryWitness e):=by
  have ordering:=investigation_causality_ordering_evidence profile initial a b pre answers two tail e same
  exact ⟨ordering.programPoints,ordering.asyncIdentities,ordering.scStructure,ordering.barriers,
    ordering.mbarriers,ordering.mbarrierSerialization,ordering.bulkCompletion,
    investigation_actual_wgmma_protocol profile initial a b pre answers two tail e same⟩

/-- The ORIGINAL memory-axiom field is likewise derived only after the
independently proved global guard failure. Final22 remain unchanged. -/
theorem investigation_actual_memory_axioms :
    ((diagnosticHistoryWitness e).graph e).toByteGraph.MemoryAxioms
      ((diagnosticHistoryWitness e).graph e).po ((diagnosticHistoryWitness e).cause e):=by
  intro noMixed
  exact False.elim ((investigation_actual_noMixed_failure profile initial a b pre answers two tail e same) noMixed)
end Actual

#print axioms investigation_causality_ordering_evidence
#print axioms investigation_actual_noMixed_failure
#print axioms investigation_actual_wgmma_result
#print axioms investigation_actual_wgmma_protocol
#print axioms investigation_original_causality_protocols
#print axioms investigation_actual_memory_axioms
end HopperMatmul.DescriptorBootstrap
