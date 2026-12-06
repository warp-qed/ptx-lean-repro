import Kernels.HopperMatmul.DescriptorBootstrapRankCtaProof
import Kernels.HopperMatmul.DescriptorBootstrapRankGroupProof
import Kernels.HopperMatmul.DescriptorBootstrapRankCompletionProof
import Kernels.HopperMatmul.NoStrongWriteProof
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

/-- Every primitive of the UNCHANGED original BC is checked. Absent cases
are excluded from actual source proofs, never from a reduced edge relation. -/
theorem investigation_primitive_rank_strict (first last : Nat)
    (edge : (diagnosticGraph e).po first last ∨
      (diagnosticGraph e).copyAwareOrder (diagnosticHistoryWitness e).barriers
        (diagnosticHistoryWitness e).mbarriers first last ∨
      (diagnosticGraph e).wgmmaProxyFenceOrder first last) :
    DiagnosticRankBefore (diagnosticGraphScore (diagnosticGraph e) first) (diagnosticGraphScore (diagnosticGraph e) last):=by
  have complete : e.execution.Complete:=by
    rw [same];exact (investigation_execution_complete profile initial a b pre answers two tail).1
  have identities:=observed_async_identities params profile initial e complete (diagnosticHistoryWitness e)
  rcases edge with before | copyAware | proxy
  · exact diagnostic_graph_po_strict (diagnosticGraph e) first last before
  · rcases copyAware with ordinary | acquire | phase | issue | copyOrder | group
    · rcases ordinary with sc | barrier | acquire | completion
      · exact False.elim sc
      · exact investigation_cta_sw_rank_strict profile initial a b pre answers two tail e same first last barrier
      · exact False.elim (graph_no_acquire_release_sw params profile initial e complete
          (diagnosticHistoryWitness e) first last acquire)
      · exact investigation_completion_sw_rank_strict profile initial a b pre answers two tail e same
          (diagnosticHistoryWitness e) first last completion
    · exact False.elim (graph_no_copy_aware_acquire_release_sw params profile initial e complete
        (diagnosticHistoryWitness e) first last acquire)
    · exact investigation_phase_sw_rank_strict profile initial a b pre answers two tail e same first last phase
    · exact diagnostic_async_issue_order_strict (diagnosticGraph e) identities first last issue
    · exact False.elim (graph_source_no_copy_read_write_order params profile initial e complete
        (diagnosticHistoryWitness e) first last copyOrder)
    · exact diagnostic_group_completion_rank_strict params profile initial e complete
        (diagnosticHistoryWitness e) identities first last group
  · exact diagnostic_wgmma_proxy_order_strict (diagnosticGraph e) first last proxy

/-- Strictness propagates through the complete original BC transitive
closure. Event list enumeration is not interpreted as causal order. -/
theorem investigation_base_causality_rank_strict (first last : Nat)
    (path : (diagnosticGraph e).wgmmaAwareBaseCausality (diagnosticHistoryWitness e).barriers
      (diagnosticHistoryWitness e).mbarriers first last) :
    DiagnosticRankBefore (diagnosticGraphScore (diagnosticGraph e) first) (diagnosticGraphScore (diagnosticGraph e) last):=by
  have primitive:=(diagnosticGraph e).wgmma_base_primitive_path
    (diagnosticHistoryWitness e).barriers (diagnosticHistoryWitness e).mbarriers first last path
  clear path
  induction primitive with
  | edge edge=>exact investigation_primitive_rank_strict profile initial a b pre answers two tail e same _ _ edge
  | tail before edge ih=>
    exact diagnosticRank_transitive _ _ _ ih
      (investigation_primitive_rank_strict profile initial a b pre answers two tail e same _ _ edge)
end Actual

#print axioms investigation_primitive_rank_strict
#print axioms investigation_base_causality_rank_strict
end HopperMatmul.DescriptorBootstrap
