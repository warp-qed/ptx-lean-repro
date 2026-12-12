import Common.Proof.Correspondence.WgmmaRegisterCorrespondence
import Common.Proof.Correspondence.WgmmaResultCorrespondence

namespace PTX.Model.WgmmaRegisterSpecification

/-- Replace only the register guard by the explicit actual-prefix and
commit-count clauses. Collective/source/noMixed obligations remain intact. -/
def GuardedResult {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) (matching : WgmmaMatching)
    (cause : PhysicalByte → Rel Nat) : Prop :=
  ∀ operation point n (record : WgmmaIssueRecord n) group,
    graph.wgmmaIssue? operation=some (point,⟨n,record⟩) →
    graph.validWgmmaGroup matching operation point record group →
    graph.toByteGraph.noMixedSizeRace graph.po cause →
    (∀ lane,RegisterSafe graph execution (group.id lane) (group.point lane) (group.record lane)) →
    graph.wgmmaGroupInputsUntainted cause group →
    WgmmaFragmentSpecification.Result group.record (wgmmaThreadLane point.thread) record.result

theorem guarded_result_iff {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) (matching : WgmmaMatching)
    (cause : PhysicalByte → Rel Nat) :
    graph.WgmmaResultRule execution matching cause ↔ GuardedResult graph execution matching cause := by
  simp only [ExecutionGraph.WgmmaResultRule,GuardedResult,
    ExecutionGraph.wgmmaGroupSynchronized,ExecutionGraph.wgmmaGroupRegisterSafe,
    register_safe_iff,WgmmaFragmentSpecification.result_iff]
  constructor
  · intro rule operation point n record group found valid noMixed registers untainted
    exact rule operation point n record group found valid ⟨noMixed,registers,untainted⟩
  · intro rule operation point n record group found valid synchronized
    exact rule operation point n record group found valid synchronized.1 synchronized.2.1 synchronized.2.2

#print axioms guarded_result_iff
end PTX.Model.WgmmaRegisterSpecification

namespace PTX.Model

theorem CandidateConstraints.wgmma_register_result (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    context.forEachProtocol (witness.graph context)
      (fun snapshot graph => WgmmaRegisterSpecification.GuardedResult graph snapshot.observed.execution
        witness.wgmma (witness.cause context)) := by
  cases context with
  | single observed => exact (WgmmaRegisterSpecification.guarded_result_iff _ _ _ _).mp checks.wgmma.result
  | stream trace plan =>
      intro snapshot member
      exact (WgmmaRegisterSpecification.guarded_result_iff _ _ _ _).mp (checks.wgmma snapshot member).result

theorem Consistent.wgmma_register_result (context : ExecutionContext) (consistent : Consistent context) :
    ∃ witness,CandidateConstraints context witness ∧
      context.forEachProtocol (witness.graph context)
        (fun snapshot graph => WgmmaRegisterSpecification.GuardedResult graph snapshot.observed.execution
          witness.wgmma (witness.cause context)) := by
  obtain ⟨witness,checks⟩ := consistent.context_witness
  exact ⟨witness,checks,checks.wgmma_register_result context witness⟩

#print axioms CandidateConstraints.wgmma_register_result
#print axioms Consistent.wgmma_register_result
end PTX.Model
