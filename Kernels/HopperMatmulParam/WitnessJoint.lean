import Kernels.HopperMatmulParam.WitnessCopyMBarrierProtocolProof
import Kernels.HopperMatmulParam.WitnessWgmmaProtocolProof
import Kernels.HopperMatmulParam.WitnessMBarrierProtocolProof
import Kernels.HopperMatmulParam.SourceEventFormsSCProof
import Kernels.HopperMatmulParam.GraphFoundationProof
import Kernels.HopperMatmulParam.WitnessMBarrierCausalOrderProof
import Common.Proof.Relations.CausalityProtocolEvidence
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Relation parameters only. Dummy matchings are replaced below, and are
never asserted to satisfy CandidateConstraints. There is no Oracle/output
parameter and no assumed instruction or completion order. -/
def matrixRelationSeed
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) : ConsistencyWitness :=
  { hardware := .empty
    rf := rf
    co := co
    sc := fun _ _ => False
    barriers := ⟨fun _ => 0⟩
    mbarriers := { history := fun _ => [],state := fun _ _ => .initial,selectedPhase := fun _ => 0 }
    shuffles := ⟨fun _ => 0⟩
    mma := ⟨fun _ => 0⟩
    ldMatrix := ⟨fun _ => 0⟩
    wgmma := ⟨fun _ => 0⟩
    wgmmaControls := ⟨fun _ => 0⟩ }

/-- ONE relation/matching witness on the named actual matrix candidate.
All source-derived protocols use the same graph; rf/co are the remaining
relations to construct, not assumed correct here. -/
noncomputable def matrixJointWitness
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) : ConsistencyWitness :=
  { matrixRelationSeed rf co with
    barriers := matrixCtaMatching p profile initial a b pre (matrixRelationSeed rf co)
    mbarriers := matrixMBarrierMatching p profile initial a b pre
    wgmma := matrixWgmmaMatching p profile initial a b pre (matrixRelationSeed rf co)
    wgmmaControls := matrixCollectiveMatching p profile initial a b pre }

theorem matrix_joint_graph
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) :
    (matrixJointWitness p profile initial a b pre rf co).graph (matrixObserved p profile initial a b pre) =
      (matrixRelationSeed rf co).graph (matrixObserved p profile initial a b pre) := rfl

theorem matrix_joint_cta_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) :
    let w := matrixJointWitness p profile initial a b pre rf co
    (w.graph (matrixObserved p profile initial a b pre)).FullCTABarrierRules (geometry p) w.barriers := by
  exact matrix_cta_protocol p profile initial a b pre (matrixRelationSeed rf co)

theorem matrix_joint_mbarrier_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) :
    let w := matrixJointWitness p profile initial a b pre rf co
    (w.graph (matrixObserved p profile initial a b pre)).MBarrierProtocol w.mbarriers := by
  exact matrix_mbarrier_protocol p profile initial a b pre (matrixRelationSeed rf co)

theorem matrix_joint_wgmma_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) :
    let w := matrixJointWitness p profile initial a b pre rf co
    (w.graph (matrixObserved p profile initial a b pre)).WgmmaProtocol
      (matrixObserved p profile initial a b pre).execution w.wgmma w.wgmmaControls
      (w.cause (matrixObserved p profile initial a b pre)) := by
  exact matrix_wgmma_protocol p profile initial a b pre (matrixRelationSeed rf co) _

/-- Actual source-selected history is compatible with full COMMON BC.
RF/co remain arbitrary relation parameters; no memory acceptance is assumed. -/
theorem matrix_joint_mbarrier_serialization
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) :
    let w := matrixJointWitness p profile initial a b pre rf co
    ExecutionGraph.mbarrierCausalityCompatible w.mbarriers
      (w.base (matrixObserved p profile initial a b pre)) := by
  exact matrix_mbarrier_causality_compatible p profile initial a b pre (matrixRelationSeed rf co) rfl

theorem matrix_joint_causal_protocols
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) :
    CausalityProtocolEvidence (matrixObserved p profile initial a b pre)
      (matrixJointWitness p profile initial a b pre rf co) := by
  let e := matrixObserved p profile initial a b pre
  let w := matrixJointWitness p profile initial a b pre rf co
  have complete := matrix_observed_complete p profile initial a b pre
  exact {
    programPoints := graph_source_unique_program_points p profile initial a b pre e complete w
    asyncIdentities := graph_source_async_identity_rules p profile initial a b pre e complete w
    scStructure := graph_source_sc_structure p profile initial a b pre e complete w rfl
    barriers := matrix_joint_cta_protocol p profile initial a b pre rf co
    mbarriers := matrix_joint_mbarrier_protocol p profile initial a b pre rf co
    mbarrierSerialization := matrix_joint_mbarrier_serialization p profile initial a b pre rf co
    bulkCompletion := matrix_bulk_completion_protocol p profile initial a b pre w
    wgmma := matrix_joint_wgmma_protocol p profile initial a b pre rf co }

#print axioms matrix_joint_mbarrier_serialization
#print axioms matrix_joint_causal_protocols
#print axioms matrix_joint_graph
#print axioms matrix_joint_cta_protocol
#print axioms matrix_joint_mbarrier_protocol
#print axioms matrix_joint_wgmma_protocol
end HopperMatmulParam.Witness
