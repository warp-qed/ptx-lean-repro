import Common.Proof.Correspondence.WgmmaProtocolCorrespondence

namespace PTX.Model.PaperWgmma

/-- All current group/source,collective-control and computed result fields.
This comparison is not a hardware/complete-ISA behavior inclusion theorem. -/
structure FullRules {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) (matching : WgmmaMatching)
    (controls : WgmmaControlMatching) (cause : PhysicalByte → Rel Nat) : Prop where
  groups : GroupRules graph kernel.geometry matching
  controls : ControlRules graph kernel.geometry controls
  result : ∀ operation point n (record : WgmmaIssueRecord n) group,
    IssueAt graph operation point record → Group graph matching operation point record group →
    graph.toByteGraph.noMixedSizeRace graph.po cause →
    (∀ lane,WgmmaRegisterSpecification.RegisterSafe graph execution
      (group.id lane) (group.point lane) (group.record lane)) →
    graph.wgmmaGroupInputsUntainted cause group →
    WgmmaFragmentSpecification.Result group.record (wgmmaThreadLane point.thread) record.result

theorem full_rules_iff {kernel : KernelLaunch} (graph : ExecutionGraph SymbolicByte)
    (execution : ExecutionCandidate kernel) (matching : WgmmaMatching)
    (controls : WgmmaControlMatching) (cause : PhysicalByte → Rel Nat) :
    graph.WgmmaProtocol execution matching controls cause ↔ FullRules graph execution matching controls cause := by
  constructor
  · intro rules
    refine ⟨(group_rules_iff _ _ _).mp rules.groups,(control_rules_iff _ _ _).mp rules.collectiveControls,?_⟩
    have result := (WgmmaRegisterSpecification.guarded_result_iff _ _ _ _).mp rules.result
    simpa only [WgmmaRegisterSpecification.GuardedResult,issue_view,group_iff] using result
  · intro rules
    refine ⟨(group_rules_iff _ _ _).mpr rules.groups,(control_rules_iff _ _ _).mpr rules.controls,?_⟩
    apply (WgmmaRegisterSpecification.guarded_result_iff _ _ _ _).mpr
    simpa only [WgmmaRegisterSpecification.GuardedResult,issue_view,group_iff] using rules.result

#print axioms full_rules_iff
end PTX.Model.PaperWgmma

namespace PTX.Model

theorem CandidateConstraints.paper_wgmma (context : ExecutionContext) (witness : ConsistencyWitness)
    (checks : CandidateConstraints context witness) :
    context.forEachProtocol (witness.graph context)
      (fun snapshot graph => PaperWgmma.FullRules graph snapshot.observed.execution
        witness.wgmma witness.wgmmaControls (witness.cause context)) := by
  cases context with
  | single observed => exact (PaperWgmma.full_rules_iff _ _ _ _ _).mp checks.wgmma
  | stream trace plan =>
      intro snapshot member
      exact (PaperWgmma.full_rules_iff _ _ _ _ _).mp (checks.wgmma snapshot member)

theorem Consistent.paper_wgmma (context : ExecutionContext) (consistent : Consistent context) :
    ∃ witness,CandidateConstraints context witness ∧
      context.forEachProtocol (witness.graph context)
        (fun snapshot graph => PaperWgmma.FullRules graph snapshot.observed.execution
          witness.wgmma witness.wgmmaControls (witness.cause context)) := by
  obtain ⟨witness,checks⟩ := consistent.context_witness
  exact ⟨witness,checks,checks.paper_wgmma context witness⟩

#print axioms CandidateConstraints.paper_wgmma
#print axioms Consistent.paper_wgmma
end PTX.Model
