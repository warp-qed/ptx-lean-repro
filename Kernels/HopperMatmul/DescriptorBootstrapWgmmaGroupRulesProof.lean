import Kernels.HopperMatmul.DescriptorBootstrapWgmmaGroupProof
import Kernels.HopperMatmul.DescriptorBootstrapWgmmaInputBindingProof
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

/-- All seven fields of the ORIGINAL WgmmaGroupRules on the actual full
observed graph. Collective control and guarded result rules are separate
unproved obligations; this does not construct WgmmaProtocol or Consistent. -/
theorem investigation_wgmma_group_rules (w : ConsistencyWitness) :
    (w.graph e).WgmmaGroupRules (geometry params) (diagnosticWgmmaMatching (w.graph e)):=by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact investigation_wgmma_half_form profile initial a b pre answers two tail e same w
  · exact investigation_wgmma_group_complete profile initial a b pre answers two tail e same w
  · exact investigation_wgmma_generation_unique profile initial a b pre answers two tail e same w
  · exact investigation_wgmma_generation_order profile initial a b pre answers two tail e same w
  · exact investigation_wgmma_actual_async_issue profile initial a b pre answers two tail e same w
  · exact investigation_wgmma_shared_a_binding profile initial a b pre answers two tail e same w
  · exact investigation_wgmma_shared_b_binding profile initial a b pre answers two tail e same w

/-- This is the SAME earlier witness's WGMMA matching and graph. It does not
choose another relation/witness or impose synchronized input values. -/
theorem investigation_same_witness_wgmma_groups :
    ((diagnosticHistoryWitness e).graph e).WgmmaGroupRules (geometry params) (diagnosticHistoryWitness e).wgmma:=
  investigation_wgmma_group_rules profile initial a b pre answers two tail e same (diagnosticHistoryWitness e)
end Actual

#print axioms investigation_wgmma_group_rules
#print axioms investigation_same_witness_wgmma_groups
end HopperMatmul.DescriptorBootstrap
