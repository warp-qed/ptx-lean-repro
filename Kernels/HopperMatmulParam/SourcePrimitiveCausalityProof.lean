import Kernels.HopperMatmulParam.SourceCausalityReductionProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Only a proof description of the actual remaining primitive edges.
Equivalence below derives the removed branches from this source's absence
and weak-write proofs. The COMMON base-causality definition is untouched. -/
def MatrixPrimitiveOrder (g : ExecutionGraph SymbolicByte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (x y : Nat) : Prop :=
  g.po x y ∨ g.barrierSW barriers x y ∨ g.completionSW x y ∨
    g.mbarrierPhaseSW mbarriers x y ∨ g.asyncIssueOrder x y ∨
    g.groupCompletionOrder x y ∨ g.wgmmaProxyFenceOrder x y

theorem graph_source_base_primitive_path
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (empty : w.sc = fun _ _ => False)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (x y : Nat) (path : (w.graph e).wgmmaAwareBaseCausality barriers mbarriers x y) :
    Rel.TC (MatrixPrimitiveOrder (w.graph e) barriers mbarriers) x y := by
  apply Rel.tc_mono ?_ ((w.graph e).wgmma_base_primitive_path barriers mbarriers x y path)
  intro first last edge
  change MatrixPrimitiveOrder (w.graph e) barriers mbarriers first last
  unfold MatrixPrimitiveOrder
  rcases edge with before | order | proxy
  · exact Or.inl before
  · rcases order with ordinary | release | phase | issueOrder | copy | group
    · rcases ordinary with scEdge | cta | release | completion
      · change w.sc first last at scEdge
        rw [empty] at scEdge
        cases scEdge
      · exact Or.inr (Or.inl cta)
      · exact False.elim (graph_source_no_ordinary_acquire_release p profile initial a b pre e complete w first last release)
      · exact Or.inr (Or.inr (Or.inl completion))
    · exact False.elim (graph_source_no_copy_acquire_release p profile initial a b pre e complete w mbarriers first last release)
    · exact Or.inr (Or.inr (Or.inr (Or.inl phase)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl issueOrder))))
    · exact False.elim (graph_source_no_copy_read_write_order p profile initial a b pre e complete w first last copy)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl group)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (proxy))))))

theorem graph_source_primitive_path_into_base
    (g : ExecutionGraph SymbolicByte) (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (x y : Nat) (path : Rel.TC (MatrixPrimitiveOrder g barriers mbarriers) x y) :
    g.wgmmaAwareBaseCausality barriers mbarriers x y := by
  apply g.primitive_path_wgmma_base barriers mbarriers x y
  apply Rel.tc_mono ?_ path
  intro first last edge
  rcases edge with before | cta | completion | phase | issueOrder | group | proxy
  · exact Or.inl before
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inl cta))))
  · exact Or.inr (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr completion)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inl phase))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl issueOrder)))))
  · exact Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr group))))))
  · exact Or.inr (Or.inr proxy)

theorem graph_source_base_iff_primitive_path
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (empty : w.sc = fun _ _ => False)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (x y : Nat) :
    (w.graph e).wgmmaAwareBaseCausality barriers mbarriers x y ↔
      Rel.TC (MatrixPrimitiveOrder (w.graph e) barriers mbarriers) x y :=
  ⟨graph_source_base_primitive_path p profile initial a b pre e complete w empty barriers mbarriers x y,
    graph_source_primitive_path_into_base (w.graph e) barriers mbarriers x y⟩

#print axioms graph_source_base_primitive_path
#print axioms graph_source_base_iff_primitive_path
end HopperMatmulParam
