import Kernels.AmpereTiledMatmul.CorrectnessProof
import Kernels.AmpereTiledMatmul.WitnessJointCertificateProof

-- Public proof entry point: universal correctness, a same-model execution
-- witness for each original Pre, and independent Pre satisfiability.
#print axioms AmpereTiledMatmul.Verification.original_pre_correct
#print axioms AmpereTiledMatmul.Witness.original_pre_joint_nonvacuity
#print axioms AmpereTiledMatmul.pre_satisfiable
