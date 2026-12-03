import Kernels.AmpereTiledMatmul.BootstrapAbsentProtocols
namespace AmpereTiledMatmul.ParameterDependencyForward
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

noncomputable def relationWitness (profile : MachineProfile) : ConsistencyWitness :=
  {rf:=fun _ _ _=>False,co:=fun _ _ _=>False,sc:=fun _ _=>False
   barriers:=barrierMatching profile,mbarriers:=ExecutionGraph.emptyMBarrierMatching
   shuffles:=⟨fun _=>0⟩,mma:=mmaMatching,ldMatrix:=ldMatching profile
   wgmma:=⟨fun _=>0⟩,wgmmaControls:=⟨fun _=>0⟩}

theorem actual_candidate_constraints (profile : MachineProfile) :
    CandidateConstraints (observed profile) (relationWitness profile) where
  hardwarePlacement:=ExecutionGraph.placement_rules_of_no_reads (graph profile)
    (geometry params).threads .empty (graph_no_placement profile)
  faultFree:=observed_fault_free profile
  ownership:=graph_ownership profile
  programPoints:=graph_program_points profile
  asyncIdentities:=graph_async_identities profile
  asyncSlots:=graph_async_origins profile
  readsFromEndpoints:=graph_rf_endpoints profile
  coherenceEndpoints:=graph_co_endpoints profile
  scStructure:=graph_sc_structure profile
  proxyFenceForms:=by
    intro id point fence h
    change (graph profile).proxyFence? id=some (point,fence) at h
    rw [graph_no_proxy_fence profile] at h
    cases h
  fullBarrierArrivals:=by
    intro id point use h
    rw [(arrival_classification profile id point use h).1]
    rfl
  fullBarrierReturns:=by
    intro id point use h
    rw [(return_classification profile id point use h).1]
    rfl
  barriers:=actual_barrier_protocol profile
  mbarriers:=actual_mbarrier_protocol profile
  mbarrierSerialization:=ExecutionGraph.empty_mbarrier_serialization _
  bulkCompletion:=actual_bulk_completion profile
  copyMBarrierCompletion:=actual_copy_mbarrier_completion profile
  shuffles:=actual_shuffle_protocol profile _
  mma:=actual_mma_protocol profile
  ldMatrix:=actual_ld_protocol profile
  wgmma:=actual_wgmma_protocol profile _ _ _
  memory:=actual_memory_axioms profile _ _

theorem actual_component_consistent (profile : MachineProfile) :
    ComponentConsistent (observed profile) :=
  ⟨relationWitness profile,actual_candidate_constraints profile⟩

theorem actual_consistent (profile : MachineProfile) : Consistent (observed profile) :=
  ⟨AmpereTiledMatmul.kernel_admitted params profile initial a b original_pre,
    actual_component_consistent profile⟩

theorem actual_consistent_complete (profile : MachineProfile) :
    Consistent (observed profile) ∧ (observed profile).execution.Complete :=
  ⟨actual_consistent profile,observed_complete profile⟩

#print axioms actual_consistent
#print axioms actual_consistent_complete
#print axioms actual_candidate_constraints
#print axioms actual_component_consistent
end AmpereTiledMatmul.ParameterDependencyForward
