import Common.PTX.MemoryModel.Relations.WgmmaOrdering

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- The witness stores generating SC edges. The corresponding strict
partial order is their nonempty transitive closure, not a total order. -/
def fenceSCOrder (g : ExecutionGraph Byte) : Rel Nat := Rel.TC g.sc

theorem fenceSCOrder_irreflexive (g : ExecutionGraph Byte) (structure_ok : g.SCStructure) :
    Rel.Irreflexive g.fenceSCOrder := structure_ok.1

theorem fenceSCOrder_transitive (g : ExecutionGraph Byte) :
    Rel.Transitive g.fenceSCOrder := by
  intro x y z before after
  exact Rel.tc_trans before after

theorem fenceSCOrder_endpoints (g : ExecutionGraph Byte) (structure_ok : g.SCStructure)
    {x y : Nat} (path : g.fenceSCOrder x y) : g.isSC x ∧ g.isSC y := by
  induction path with
  | edge step=>
      exact ⟨(structure_ok.2.1 _ _ step).1,(structure_ok.2.1 _ _ step).2⟩
  | tail pathPrefix step previous=>
      exact ⟨previous.1,(structure_ok.2.1 _ _ step).2⟩

theorem fenceSCOrder_compares_strong_fences (g : ExecutionGraph Byte)
    (structure_ok : g.SCStructure) {x y : Nat} (distinct : x≠y)
    (first : g.isSC x) (second : g.isSC y) (strong : g.strong x y) :
    g.fenceSCOrder x y ∨ g.fenceSCOrder y x := by
  rcases structure_ok.2.2 x y distinct first second strong with forward | backward
  · exact Or.inl (Rel.TC.edge forward)
  · exact Or.inr (Rel.TC.edge backward)

/-- Specification-side presentation with the full strict SC order in the
synchronization relation. It is used for semantic comparison; it does not
add another execution model or replace the existing runtime definitions. -/
def ordinaryBaseWithFenceSCOrder (g : ExecutionGraph Byte) (matching : BarrierMatching) : Rel Nat :=
  Rel.TC (Rel.union g.po (fun x y=>
    g.fenceSCOrder x y ∨ g.barrierSW matching x y ∨
      g.acquireReleaseSW x y ∨ g.completionSW x y))

/-- Taking SC closure before or inside base causality gives exactly the
same relation. This justifies the generator representation without adding
the separately omitted Fence-SC axiom or making final byte cause transitive. -/
theorem ordinary_base_iff_closed_fence_sc (g : ExecutionGraph Byte)
    (matching : BarrierMatching) (x y : Nat) :
    g.ordinaryBaseCausality matching x y ↔ g.ordinaryBaseWithFenceSCOrder matching x y := by
  constructor
  · intro path
    apply Rel.tc_mono ?_ path
    intro a b edge
    change g.po a b ∨ (g.sc a b ∨ g.barrierSW matching a b ∨
      g.acquireReleaseSW a b ∨ g.completionSW a b) at edge
    change g.po a b ∨ (g.fenceSCOrder a b ∨ g.barrierSW matching a b ∨
      g.acquireReleaseSW a b ∨ g.completionSW a b)
    rcases edge with before | ordered | barrier | releaseAcquire | completion
    · exact Or.inl before
    · exact Or.inr (Or.inl (Rel.TC.edge ordered))
    · exact Or.inr (Or.inr (Or.inl barrier))
    · exact Or.inr (Or.inr (Or.inr (Or.inl releaseAcquire)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr completion)))
  · intro path
    apply Rel.tc_of_transitive (g.ordinary_base_transitive matching)
    apply Rel.tc_mono ?_ path
    intro a b edge
    change g.po a b ∨ (g.fenceSCOrder a b ∨ g.barrierSW matching a b ∨
      g.acquireReleaseSW a b ∨ g.completionSW a b) at edge
    rcases edge with before | ordered | barrier | releaseAcquire | completion
    · exact g.po_into_ordinary_base matching before
    · exact Rel.tc_mono (r:=g.sc) (s:=Rel.union g.po (g.ordinarySW matching))
        (by intro a b step; exact Or.inr (Or.inl step)) ordered
    · exact g.sw_into_ordinary_base matching (Or.inr (Or.inl barrier))
    · exact g.sw_into_ordinary_base matching (Or.inr (Or.inr (Or.inl releaseAcquire)))
    · exact g.sw_into_ordinary_base matching (Or.inr (Or.inr (Or.inr completion)))

#print axioms fenceSCOrder_irreflexive
#print axioms fenceSCOrder_transitive
#print axioms fenceSCOrder_endpoints
#print axioms fenceSCOrder_compares_strong_fences
#print axioms ordinary_base_iff_closed_fence_sc


/-- Closing SC generators explicitly inside the actual integrated base
does not add any base edge, including when copy/mbarrier/WGMMA are present. -/
theorem fence_sc_path_into_wgmma_base (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    {x y : Nat} (path : g.fenceSCOrder x y) :
    g.wgmmaAwareBaseCausality barriers mbarriers x y := by
  have closed : g.ordinaryBaseWithFenceSCOrder barriers x y :=
    Rel.TC.edge (Or.inr (Or.inl path))
  have ordinary := (g.ordinary_base_iff_closed_fence_sc barriers x y).mpr closed
  exact g.copy_aware_base_subset_wgmma_base barriers mbarriers
    (g.ordinary_base_subset_copy_aware_base barriers mbarriers ordinary)

theorem integrated_base_unchanged_by_explicit_sc_closure (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    Rel.TC (Rel.union (g.wgmmaAwareBaseCausality barriers mbarriers) g.fenceSCOrder) =
      g.wgmmaAwareBaseCausality barriers mbarriers := by
  funext x y
  apply propext
  constructor
  · intro path
    apply Rel.tc_of_transitive (r:=g.wgmmaAwareBaseCausality barriers mbarriers)
      (by intro a b c first second; exact Rel.tc_trans first second)
    apply Rel.tc_mono ?_ path
    intro a b edge
    rcases edge with integrated | closedSC
    · exact integrated
    · exact g.fence_sc_path_into_wgmma_base barriers mbarriers closedSC
  · intro path
    exact Rel.TC.edge (Or.inl path)

#print axioms fence_sc_path_into_wgmma_base
#print axioms integrated_base_unchanged_by_explicit_sc_closure

end PTX.Model.ExecutionGraph
