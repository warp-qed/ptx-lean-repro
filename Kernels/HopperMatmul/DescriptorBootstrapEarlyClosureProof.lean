import Common.PTX.CausalityProtocolEvidence
import Kernels.HopperMatmul.DescriptorBootstrapEarlyOrderProof
import Kernels.HopperMatmul.NoOrdinaryFenceGraphProof
import Kernels.HopperMatmul.NoStrongWriteProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every original primitive BC generator preserves the actual early cut
backwards. SC and release/acquire branches are excluded by source provenance;
all other original generators,including API kernelStart,are retained. -/
theorem investigation_primitive_preserves_early
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (constraints : CausalityProtocolEvidence e w) (first last : Nat) (early : Early (w.graph e) last)
    (edge : (w.graph e).po first last ∨ (w.graph e).copyAwareOrder w.barriers w.mbarriers first last ∨
      (w.graph e).wgmmaProxyFenceOrder first last) : Early (w.graph e) first:=by
  have complete : e.execution.Complete:=by
    rw [same]
    exact (investigation_execution_complete profile initial a b pre answers two tail).1
  rcases edge with before | order | fence
  · exact po_preserves_early (w.graph e) first last early before
  · rcases order with ordinary | release | phase | issue | copy | group
    · rcases ordinary with sc | barrier | release | api
      · exact False.elim (graph_no_sc_edge params profile initial e complete w constraints.scStructure first last sc)
      · exact investigation_cta_edge_preserves_early profile initial a b pre answers two tail e same w constraints
          first last early barrier
      · exact False.elim (graph_no_acquire_release_sw params profile initial e complete w first last release)
      · exact completion_preserves_early (w.graph e) first last early api
    · exact False.elim (graph_no_copy_aware_acquire_release_sw params profile initial e complete w first last release)
    · exact False.elim (investigation_mbarrier_phase_not_into_early profile initial a b pre answers two tail e same w first last early phase)
    · exact async_issue_preserves_early (w.graph e) constraints.asyncIdentities first last early issue
    · exact copy_read_write_preserves_early (w.graph e) constraints.asyncIdentities first last early copy
    · exact False.elim (investigation_group_completion_not_into_early profile initial a b pre answers two tail e same w first last early group)
  · exact wgmma_proxy_preserves_early (w.graph e) first last early fence

/-- The original nested transitive closures preserve the cut. No extra
acyclicity,oracle condition,ordering edge or restriction on Pre is used. -/
theorem investigation_base_preserves_early
    (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner params)) (b : Matrix (inner params) 8) (pre : Pre params initial a b)
    (answers : ThreadCoord (geometry params) → Witness.LoopAnswers)
    (two : ∀ thread slice role element,((answers thread).payload slice role element).size=2)
    (tail : ThreadCoord (geometry params) → Oracle)
    (e : ObservedExecution (kernel params profile initial))
    (same : e.execution=execution profile initial answers tail) (w : ConsistencyWitness)
    (constraints : CausalityProtocolEvidence e w) (first last : Nat)
    (path : (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers first last)
    (early : Early (w.graph e) last) : Early (w.graph e) first:=by
  have primitive:=(w.graph e).wgmma_base_primitive_path w.barriers w.mbarriers first last path
  have closure : ∀ x y,Rel.TC (fun x y=>(w.graph e).po x y ∨
      (w.graph e).copyAwareOrder w.barriers w.mbarriers x y ∨ (w.graph e).wgmmaProxyFenceOrder x y) x y →
      Early (w.graph e) y → Early (w.graph e) x:=by
    intro x y path
    induction path with
    | edge edge=>
      intro early
      exact investigation_primitive_preserves_early profile initial a b pre answers two tail e same w constraints _ _ early edge
    | tail before edge ih=>
      intro early
      exact ih (investigation_primitive_preserves_early profile initial a b pre answers two tail e same w constraints _ _ early edge)
  exact closure first last primitive early

#print axioms investigation_primitive_preserves_early
#print axioms investigation_base_preserves_early
end HopperMatmul.DescriptorBootstrap
