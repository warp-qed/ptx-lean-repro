import Common.Proof.Correspondence.WgmmaFragmentSpecification
import Common.PTX.MemoryModel.Consistency

namespace PTX.Model.WgmmaFragmentSpecification

/-- Matrix-result statement for actual input fragments. The reverse theorem
constructs all input matrices, so the fragment premises are not vacuous.
Each lane retains its own scale-d and sign flags. -/
def Result {n : WgmmaN} (members : Fin 128 → WgmmaIssueRecord n)
    (lane : Fin 128) (output : Fin n.accumulators → ℝ) : Prop :=
  ∀ (a : Fin 64 → Fin 16 → ℝ) (b : Fin 16 → Fin n.columns → ℝ)
      (c : Fin 64 → Fin n.columns → ℝ),
    (∀ lane element,(members lane).a element=
      a (aPosition lane element).row (aPosition lane element).column) →
    (∀ lane piece,(members lane).b piece=
      b (wgmma64B n lane piece).row (wgmma64B n lane piece).column) →
    (∀ lane element,(members lane).accumulator element=
      c (cPosition n lane element).row (cPosition n lane element).column) →
    ∀ element,output element=realFinSum 16 (fun k =>
      (if (members lane).negateA then -a (cPosition n lane element).row k else a (cPosition n lane element).row k)*
      (if (members lane).negateB then -b k (cPosition n lane element).column else b k (cPosition n lane element).column))+
      (if (members lane).accumulate then
        c (cPosition n lane element).row (cPosition n lane element).column else 0)

theorem result_iff {n : WgmmaN} (members : Fin 128 → WgmmaIssueRecord n)
    (lane : Fin 128) (output : Fin n.accumulators → ℝ) :
    (∀ element,output element=wgmma64Expected members lane element) ↔ Result members lane output := by
  constructor
  · intro result a b c ha hb hc element
    exact (result element).trans
      (expected_is_coordinate_product members a b c ha hb hc lane element)
  · intro result
    let a := wgmma64AValue members
    let b := wgmma64BValue members
    let c : Fin 64 → Fin n.columns → ℝ := fun row column =>
      let owner := wgmma64COwner n row column
      (members owner.1).accumulator owner.2
    have ha : ∀ lane element,(members lane).a element=
        a (aPosition lane element).row (aPosition lane element).column := by
      intro lane element
      simp only [a,wgmma64AValue,← a_correspondence,wgmma64A_owner_unique]
    have hb : ∀ lane piece,(members lane).b piece=
        b (wgmma64B n lane piece).row (wgmma64B n lane piece).column := by
      intro lane piece
      simp only [b,wgmma64BValue,wgmma64B_owner_unique]
    have hc : ∀ lane element,(members lane).accumulator element=
        c (cPosition n lane element).row (cPosition n lane element).column := by
      intro lane element
      simp only [c,← c_correspondence,wgmma64C_owner_unique]
    intro element
    exact (result a b c ha hb hc element).trans
      (expected_is_coordinate_product members a b c ha hb hc lane element).symm

/-- Preserve the complete computed guard: noMixed, actual register fence/wait
safety and untainted source reads. Neither the guard nor collective matching
is certified against the full ISA by this arithmetic comparison. -/
def GuardedRule {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) (matching : WgmmaMatching)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ operation point n (record : WgmmaIssueRecord n) group,
    graph.wgmmaIssue? operation=some (point,⟨n,record⟩) →
    graph.validWgmmaGroup matching operation point record group →
    graph.wgmmaGroupSynchronized execution cause group →
    Result group.record (wgmmaThreadLane point.thread) record.result

theorem guarded_rule_iff {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) (matching : WgmmaMatching)
    (cause : PhysicalByte → Rel Nat) :
    graph.WgmmaResultRule execution matching cause ↔ GuardedRule graph execution matching cause := by
  simp only [ExecutionGraph.WgmmaResultRule,GuardedRule,result_iff]

#print axioms result_iff
#print axioms guarded_rule_iff
end PTX.Model.WgmmaFragmentSpecification

namespace PTX.Model

theorem CandidateConstraints.wgmma_coordinate_result (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    context.forEachProtocol (witness.graph context)
      (fun snapshot graph => WgmmaFragmentSpecification.GuardedRule graph snapshot.observed.execution
        witness.wgmma (witness.cause context)) := by
  cases context with
  | single observed => exact (WgmmaFragmentSpecification.guarded_rule_iff _ _ _ _).mp checks.wgmma.result
  | stream trace plan =>
      intro snapshot member
      exact (WgmmaFragmentSpecification.guarded_rule_iff _ _ _ _).mp (checks.wgmma snapshot member).result

theorem Consistent.wgmma_coordinate_result (context : ExecutionContext) (consistent : Consistent context) :
    ∃ witness,CandidateConstraints context witness ∧
      context.forEachProtocol (witness.graph context)
        (fun snapshot graph => WgmmaFragmentSpecification.GuardedRule graph snapshot.observed.execution
          witness.wgmma (witness.cause context)) := by
  obtain ⟨witness,checks⟩ := consistent.context_witness
  exact ⟨witness,checks,checks.wgmma_coordinate_result context witness⟩

#print axioms CandidateConstraints.wgmma_coordinate_result
#print axioms Consistent.wgmma_coordinate_result
end PTX.Model
