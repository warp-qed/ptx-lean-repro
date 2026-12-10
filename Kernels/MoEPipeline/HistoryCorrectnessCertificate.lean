import Kernels.MoEPipeline.HistoryNonvacuityProof
import Kernels.MoEPipeline.PreSatisfiabilityProof

namespace MoEPipeline
-- Original mathematical specification,ONE common Consistent/Complete
-- execution,and independently satisfiable original Pre. Full paper/ISA
-- and native hardware semantic correspondence remain separate obligations.
#check actual_history_universal_correctness
#check actual_history_joint_nonvacuity
#check actual_history_correctness_and_nonvacuity
#check demo_pre_satisfiable
#print axioms actual_history_universal_correctness
#print axioms actual_history_joint_nonvacuity
#print axioms actual_history_correctness_and_nonvacuity
#print axioms demo_pre_satisfiable
end MoEPipeline
