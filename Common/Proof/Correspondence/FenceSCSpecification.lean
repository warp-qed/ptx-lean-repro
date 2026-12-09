import Common.Proof.Relations.SCOrderRules

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}

/-- PTX ISA 9.4 §8.9.3: a strict partial order on SC fences which
compares every morally strong distinct pair. This is the full relation,
not a generator representation. It introduces no Fence-SC axiom. -/
structure FenceSCSpecification (g : ExecutionGraph Byte) (order : Rel Nat) : Prop where
  irreflexive : Rel.Irreflexive order
  transitive : Rel.Transitive order
  endpoints : ∀ x y,order x y → g.isSC x ∧ g.isSC y
  comparesStrong : ∀ x y,x≠y → g.isSC x → g.isSC y → g.strong x y →
    order x y ∨ order y x

theorem fenceSCOrder_meets_specification (g : ExecutionGraph Byte)
    (valid : g.SCStructure) : g.FenceSCSpecification g.fenceSCOrder :=
  ⟨g.fenceSCOrder_irreflexive valid,g.fenceSCOrder_transitive,
    fun _ _ path=>g.fenceSCOrder_endpoints valid path,
    fun _ _ distinct first second strong=>
      g.fenceSCOrder_compares_strong_fences valid distinct first second strong⟩

/-- Replace relation witness data only. Event generation, po, endpoint
scope and memory accesses are unchanged. -/
def withSC (g : ExecutionGraph Byte) (order : Rel Nat) : ExecutionGraph Byte :=
  {g with sc:=order}

/-- Every order satisfying the ISA-side specification can itself be used
as the generator witness. It need not order only morally strong pairs. -/
theorem specification_as_generators (g : ExecutionGraph Byte) (order : Rel Nat)
    (valid : g.FenceSCSpecification order) : (g.withSC order).SCStructure := by
  refine ⟨?_,valid.endpoints,valid.comparesStrong⟩
  intro id path
  exact valid.irreflexive id (Rel.tc_of_transitive valid.transitive path)

theorem specification_closure_eq (g : ExecutionGraph Byte) (order : Rel Nat)
    (valid : g.FenceSCSpecification order) :
    Rel.TC order=order := by
  funext x y
  apply propext
  exact ⟨fun path=>Rel.tc_of_transitive valid.transitive path,fun edge=>Rel.TC.edge edge⟩

/-- Exact correspondence of the possible full SC orders and the closures
of admitted generator witnesses, independent of any Kernel specification. -/
theorem specification_iff_admitted_generator_closure (g : ExecutionGraph Byte)
    (order : Rel Nat) :
    g.FenceSCSpecification order ↔
      ∃ generators : Rel Nat,(g.withSC generators).SCStructure ∧ Rel.TC generators=order := by
  constructor
  · intro valid
    exact ⟨order,g.specification_as_generators order valid,
      g.specification_closure_eq order valid⟩
  · rintro ⟨generators,valid,rfl⟩
    have spec:=(g.withSC generators).fenceSCOrder_meets_specification valid
    refine ⟨spec.irreflexive,spec.transitive,?_,?_⟩
    · intro x y h
      exact spec.endpoints x y h
    · intro x y distinct first second strong
      exact spec.comparesStrong x y distinct first second strong

/-- Replacing generators by their closed order inside ordinary SW has
exactly the same base paths. The instruction-specific integrated-base
normalization theorem remains available without changing final byte cause. -/
theorem ordinary_base_with_closed_sc (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (x y : Nat) :
    g.ordinaryBaseCausality barriers x y ↔
      (g.withSC g.fenceSCOrder).ordinaryBaseCausality barriers x y :=
  g.ordinary_base_iff_closed_fence_sc barriers x y

#print axioms fenceSCOrder_meets_specification
#print axioms specification_as_generators
#print axioms specification_closure_eq
#print axioms specification_iff_admitted_generator_closure
#print axioms ordinary_base_with_closed_sc

theorem copy_base_with_closed_sc (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    (g.withSC g.fenceSCOrder).copyAwareBaseCausality barriers mbarriers=
      g.copyAwareBaseCausality barriers mbarriers := by
  funext x y
  apply propext
  constructor
  · intro path
    apply Rel.tc_of_transitive (g.copy_aware_base_transitive barriers mbarriers)
    apply Rel.tc_mono (s:=g.copyAwareBaseCausality barriers mbarriers) _ path
    intro a b edge
    rcases edge with before | ordinary | release | phase | issue | copy | group
    · exact g.po_into_copy_aware_base barriers mbarriers before
    · have hOrd:=(g.ordinary_base_with_closed_sc barriers a b).mpr
        ((g.withSC g.fenceSCOrder).sw_into_ordinary_base barriers ordinary)
      exact g.ordinary_base_subset_copy_aware_base barriers mbarriers hOrd
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inl release)))
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inl phase))))
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl issue)))))
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl copy))))))
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr group))))))
  · intro path
    apply Rel.tc_of_transitive
      ((g.withSC g.fenceSCOrder).copy_aware_base_transitive barriers mbarriers)
    apply Rel.tc_mono (s:=(g.withSC g.fenceSCOrder).copyAwareBaseCausality barriers mbarriers) _ path
    intro a b edge
    rcases edge with before | ordinary | release | phase | issue | copy | group
    · exact (g.withSC g.fenceSCOrder).po_into_copy_aware_base barriers mbarriers before
    · have hOrd:=(g.ordinary_base_with_closed_sc barriers a b).mp
        (g.sw_into_ordinary_base barriers ordinary)
      exact (g.withSC g.fenceSCOrder).ordinary_base_subset_copy_aware_base barriers mbarriers hOrd
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inl release)))
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inl phase))))
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl issue)))))
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl copy))))))
    · exact Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr group))))))

theorem integrated_base_with_closed_sc (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    (g.withSC g.fenceSCOrder).wgmmaAwareBaseCausality barriers mbarriers=
      g.wgmmaAwareBaseCausality barriers mbarriers := by
  unfold wgmmaAwareBaseCausality
  rw [g.copy_base_with_closed_sc barriers mbarriers]
  rfl

/-- Close the SC witness inside the actual computed byte cause, including
all copy/mbarrier/WGMMA completion alternatives. This changes no byte-cause
edge; it does not take a transitive closure of final cause. -/
theorem integrated_cause_with_closed_sc (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    (g.withSC g.fenceSCOrder).wgmmaAwareCause barriers mbarriers=
      g.wgmmaAwareCause barriers mbarriers := by
  have hp : (g.withSC g.fenceSCOrder).wgmmaAwareProxyPreserved barriers mbarriers=
      g.wgmmaAwareProxyPreserved barriers mbarriers := by
    funext byte x y
    unfold wgmmaAwareProxyPreserved
    rw [g.integrated_base_with_closed_sc barriers mbarriers]
    rfl
  funext byte x y
  unfold wgmmaAwareCause
  rw [hp]
  rfl

#print axioms copy_base_with_closed_sc
#print axioms integrated_base_with_closed_sc
#print axioms integrated_cause_with_closed_sc

end PTX.Model.ExecutionGraph
