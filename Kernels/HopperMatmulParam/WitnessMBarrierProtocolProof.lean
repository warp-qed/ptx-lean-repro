import Kernels.HopperMatmulParam.WitnessMBarrierOrderProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 6000000
set_option maxRecDepth 32768

/-- The COMMON eight-field protocol for the SAME matrix candidate. This
does not yet claim compatibility with final base causality or full Consistent. -/
theorem matrix_mbarrier_protocol
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) :
    (w.graph (matrixObserved p profile initial a b pre)).MBarrierProtocol
      (matrixMBarrierMatching p profile initial a b pre) := by
  refine {
    uniqueHistory := matrix_matching_unique_history p profile initial a b pre w
    covers := matrix_matching_covers p profile initial a b pre w
    entries := matrix_matching_entries p profile initial a b pre w
    initial := matrix_matching_initial p profile initial a b pre
    transition := matrix_matching_transition p profile initial a b pre w
    programOrder := matrix_matching_program_order p profile initial a b pre w
    tokenOrigin := ?_
    primaryReuseWait := matrix_matching_primary_reuse p profile initial a b pre w
  }
  intro object index id record wait token position found operation target
  exact False.elim (matrix_no_token_wait p profile initial a b pre w id record wait token found operation target)

#print axioms matrix_mbarrier_protocol
end HopperMatmulParam.Witness
