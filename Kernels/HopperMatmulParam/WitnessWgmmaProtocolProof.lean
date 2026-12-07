import Kernels.HopperMatmulParam.WitnessWgmmaCanonicalResultProof
import Kernels.HopperMatmulParam.WitnessCollectiveProtocolProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem matrix_wgmma_matched_records
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (id : Nat) (point : ProgramPoint) (record : WgmmaIssueRecord multiplySpec.n)
    (group : WgmmaGroup multiplySpec.n)
    (found : (w.graph (matrixObserved p profile initial a b pre)).wgmmaIssue? id =
      some (point,⟨multiplySpec.n,record⟩))
    (matched : (w.graph (matrixObserved p profile initial a b pre)).validWgmmaGroup
      (matrixWgmmaMatching p profile initial a b pre w) id point record group) :
    ∃ thread : ThreadCoord (geometry p), ∃ tile : Fin p.slices.toNat,
      point.thread = (geometry p).threadId thread ∧
      record = matrixWgmmaRecord p profile initial a b pre w thread tile ∧
      group.record = (matrixWgmmaGroup p profile initial a b pre w tile).record := by
  obtain ⟨thread,tile,owner,generation,recordEq⟩ :=
    matrix_wgmma_actual_record_numerics p profile initial a b pre w id point record found
  refine ⟨thread,tile,owner,recordEq,?_⟩
  funext lane
  obtain ⟨peer,peerTile,peerOwner,peerGeneration,peerRecord⟩ :=
    matrix_wgmma_actual_record_numerics p profile initial a b pre w
      (group.id lane) (group.point lane) (group.record lane) (matched lane).1
  have ordinals : peerTile.val = tile.val :=
    peerGeneration.symm.trans ((matched lane).2.2.2.1.trans generation)
  have tiles : peerTile = tile := Fin.ext ordinals
  have actualLane : wgmmaThreadLane ((geometry p).threadId peer) = lane := by
    rw [←peerOwner]
    exact (matched lane).2.2.1
  have threads : peer = coord p lane := by
    apply (geometry p).threadId_injective
    apply warpgroup_lane_identifies_thread
    · exact all_same_warpgroup p _ _
    · exact actualLane.trans (coord_lane p lane).symm
  change group.record lane = matrixWgmmaRecord p profile initial a b pre w (coord p lane) tile
  rw [peerRecord,threads,tiles]

theorem matrix_wgmma_result_rule
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (cause : PhysicalByte → Rel Nat) :
    (w.graph (matrixObserved p profile initial a b pre)).WgmmaResultRule
      (matrixObserved p profile initial a b pre).execution (matrixWgmmaMatching p profile initial a b pre w) cause := by
  intro id point n record group found matched safe element
  have shape := (graph_wgmma_signature p profile initial a b pre (matrixObserved p profile initial a b pre)
    (matrix_observed_complete p profile initial a b pre) w id point n record found).1
  subst n
  obtain ⟨thread,tile,owner,recordEq,groupEq⟩ :=
    matrix_wgmma_matched_records p profile initial a b pre w id point record group found matched
  rw [recordEq,groupEq,owner]
  exact matrix_canonical_wgmma_result p profile initial a b pre w thread tile element

/-- All three COMMON WGMMA components on the same actual matrix execution.
No full CandidateConstraints premise or expected-output axiom is used.
Final memory consistency and actual base-causality assembly remain separate. -/
theorem matrix_wgmma_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (cause : PhysicalByte → Rel Nat) :
    (w.graph (matrixObserved p profile initial a b pre)).WgmmaProtocol
      (matrixObserved p profile initial a b pre).execution
      (matrixWgmmaMatching p profile initial a b pre w)
      (matrixCollectiveMatching p profile initial a b pre) cause :=
  ⟨matrix_wgmma_group_rules p profile initial a b pre w,
    matrix_wgmma_control_protocol p profile initial a b pre w,
    matrix_wgmma_result_rule p profile initial a b pre w cause⟩

#print axioms matrix_wgmma_result_rule
#print axioms matrix_wgmma_protocol
end HopperMatmulParam.Witness
