import Kernels.HopperMatmul.DescriptorBootstrapRankCausalityProof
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

/-- The SAME concrete atomic-object history respects the FULL original BC,
including API, group completion and WGMMA proxy-fence edges. In particular,
this is stronger than its already checked programOrder field. -/
theorem investigation_mbarrier_serialization :
    ExecutionGraph.mbarrierCausalityCompatible (diagnosticHistoryWitness e).mbarriers
      ((diagnosticGraph e).wgmmaAwareBaseCausality (diagnosticHistoryWitness e).barriers
        (diagnosticHistoryWitness e).mbarriers):=by
  intro object i j first last firstPosition lastPosition path
  obtain ⟨stageA,siteA,objectA,indexA,idA⟩:=diagnosticHistory_position_data
    (diagnosticGraph e) object i first firstPosition
  obtain ⟨stageB,siteB,objectB,indexB,idB⟩:=diagnosticHistory_position_data
    (diagnosticGraph e) object j last lastPosition
  have stages:=stage_object_injective (objectA.symm.trans objectB)
  subst stageB
  have strict:=investigation_base_causality_rank_strict profile initial a b pre answers two tail e same first last path
  rw [idA,idB,investigation_site_graph_score profile initial a b pre answers two tail e same,
    investigation_site_graph_score profile initial a b pre answers two tail e same] at strict
  rw [indexA,indexB]
  exact diagnosticMBarrierRank_strict_implies_index stageA siteA.val siteB.val strict

/-- Six of the eight ORIGINAL causality evidence fields on ONE witness.
BulkCompletion and full WgmmaProtocol remain explicit open obligations; this
conjunction is not Consistent, CandidateConstraints, or a counterexample. -/
theorem investigation_six_protocol_fields :
    (diagnosticGraph e).uniqueProgramPoints ∧
    (diagnosticGraph e).AsyncIdentityRules ∧
    (diagnosticGraph e).SCStructure ∧
    (diagnosticGraph e).FullCTABarrierRules (geometry params) (diagnosticHistoryWitness e).barriers ∧
    (diagnosticGraph e).MBarrierProtocol (diagnosticHistoryWitness e).mbarriers ∧
    ExecutionGraph.mbarrierCausalityCompatible (diagnosticHistoryWitness e).mbarriers
      ((diagnosticGraph e).wgmmaAwareBaseCausality (diagnosticHistoryWitness e).barriers
        (diagnosticHistoryWitness e).mbarriers):=by
  obtain ⟨points,identities,sc,barriers,mbarriers⟩:=
    investigation_five_protocol_fields profile initial a b pre answers two tail e same
  exact ⟨points,identities,sc,barriers,mbarriers,
    investigation_mbarrier_serialization profile initial a b pre answers two tail e same⟩
end Actual

#print axioms investigation_mbarrier_serialization
#print axioms investigation_six_protocol_fields
end HopperMatmul.DescriptorBootstrap
