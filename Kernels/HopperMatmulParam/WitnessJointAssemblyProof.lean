import Kernels.HopperMatmulParam.WitnessJoint
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Exact assembly boundary, retaining ALL ORIGINAL CandidateConstraints.
The three displayed obligations remain UNPROVED for the constructed matrix
candidate. This conditional theorem is not a non-vacuity/Consistent result. -/
theorem matrix_candidate_constraints_of_remaining
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop)
    (reads : ((matrixJointWitness p profile initial a b pre rf co).graph
      (matrixObserved p profile initial a b pre)).rfEndpoints)
    (writes : ((matrixJointWitness p profile initial a b pre rf co).graph
      (matrixObserved p profile initial a b pre)).coEndpoints)
    (memory : ((matrixJointWitness p profile initial a b pre rf co).graph
      (matrixObserved p profile initial a b pre)).toByteGraph.MemoryAxioms
      ((matrixJointWitness p profile initial a b pre rf co).graph (matrixObserved p profile initial a b pre)).po
      ((matrixJointWitness p profile initial a b pre rf co).cause (matrixObserved p profile initial a b pre))) :
    CandidateConstraints (matrixObserved p profile initial a b pre)
      (matrixJointWitness p profile initial a b pre rf co) := by
  let e := matrixObserved p profile initial a b pre
  let w := matrixJointWitness p profile initial a b pre rf co
  have complete := matrix_observed_complete p profile initial a b pre
  exact {
    hardwarePlacement := graph_source_placement_rules p profile initial a b pre e complete w
    faultFree := ExecutionCandidate.complete_faultFree _ complete
    ownership := graph_event_ownership p profile initial a b pre e w complete
    programPoints := graph_source_unique_program_points p profile initial a b pre e complete w
    asyncIdentities := graph_source_async_identity_rules p profile initial a b pre e complete w
    asyncSlots := graph_source_unique_async_origins p profile initial a b pre e complete w
    readsFromEndpoints := reads
    coherenceEndpoints := writes
    scStructure := graph_source_sc_structure p profile initial a b pre e complete w rfl
    proxyFenceForms := graph_source_proxy_fence_forms p profile initial a b pre e complete w
    fullBarrierArrivals := graph_full_barrier_arrivals p profile initial a b pre e w complete
    fullBarrierReturns := graph_full_barrier_returns p profile initial a b pre e w complete
    barriers := matrix_joint_cta_protocol p profile initial a b pre rf co
    mbarriers := matrix_joint_mbarrier_protocol p profile initial a b pre rf co
    mbarrierSerialization := matrix_joint_mbarrier_serialization p profile initial a b pre rf co
    bulkCompletion := matrix_bulk_completion_protocol p profile initial a b pre w
    copyMBarrierCompletion := matrix_copy_mbarrier_protocol p profile initial a b pre w w.mbarriers
    shuffles := graph_source_shuffle_protocol p profile initial a b pre e complete w w.shuffles
    mma := graph_source_mma_protocol p profile initial a b pre e complete w w.mma
    ldMatrix := graph_source_ldmatrix_protocol p profile initial a b pre e complete w w.ldMatrix
    wgmma := matrix_joint_wgmma_protocol p profile initial a b pre rf co
    memory := memory }

#print axioms matrix_candidate_constraints_of_remaining
end HopperMatmulParam.Witness
