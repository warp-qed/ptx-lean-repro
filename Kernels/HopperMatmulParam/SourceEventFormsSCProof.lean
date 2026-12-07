import Kernels.HopperMatmulParam.SourceEventFormsUnusedProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Empty SC generators are lawful because this actual kernel has no SC
fence event. No SC memory axiom is added. -/
theorem graph_source_sc_structure
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (empty : w.sc = fun _ _ => False) : (w.graph e).SCStructure := by
  have noSC := graph_source_no_sc p profile initial a b pre e complete w
  refine ⟨?_,?_,?_⟩
  · change Rel.Acyclic w.sc
    rw [empty]
    have noPath : ∀ x y : Nat,¬Rel.TC (fun _ _ : Nat => False) x y := by
      intro x y path
      induction path with
      | edge h => cases h
      | tail _ h _ => cases h
    exact fun id path => noPath id id path
  · intro x y edge
    change w.sc x y at edge
    rw [empty] at edge
    cases edge
  · intro x y different first last strong
    exact False.elim (noSC x first)

#print axioms graph_source_sc_structure
end HopperMatmulParam
