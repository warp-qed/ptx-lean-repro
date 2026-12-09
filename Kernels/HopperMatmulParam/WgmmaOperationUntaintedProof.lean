import Kernels.HopperMatmulParam.WgmmaInputsUntaintedProof
import Common.Proof.Execution.Collectives.WgmmaInputOwnershipRules
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Original-Pre untaintedness exposed at the actual operation boundary,
so scalar operand-value lemmas need no additional data guard. -/
theorem graph_wgmma_operation_inputs_untainted
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w)
    (admitted : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (operation : Nat) (point : ProgramPoint) (n : WgmmaN) (record : WgmmaIssueRecord n)
    (found : (w.graph e).wgmmaIssue? operation=some (point,⟨n,record⟩)) :
    ∀ read byte,(w.graph e).wgmmaReadOf operation read →
      (w.graph e).toByteGraph.readsByte read byte →
      ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte := by
  obtain ⟨group,matched,launched⟩:=constraints.wgmma.groups.complete operation point n record found
  have safe:=graph_wgmma_group_inputs_untainted p profile initial a b pre e w constraints
    admitted complete operation point n record group matched
  have own:=(w.graph e).wgmma_group_contains_issuing_thread e.execution w.wgmma _
    (w.cause e) constraints.wgmma operation point n record group found matched
  intro read byte readOf reading
  apply safe (wgmmaThreadLane point.thread) read byte
  · simpa only [own] using readOf
  · exact reading

#print axioms graph_wgmma_operation_inputs_untainted
end HopperMatmulParam
