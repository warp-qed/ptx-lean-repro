import Common.Proof.Relations.CausalityProtocolEvidence
namespace PTX.Model

/-- Proof-only ordering evidence, not an execution acceptance predicate.
It contains the seven original non-WGMMA causal protocols plus the original
WgmmaGroupRules actually used by the source-order arguments. It deliberately
requires neither memory axioms nor the guarded WGMMA result rule: deriving
those guards must not presuppose the rules they guard. Full consistency
still requires every ORIGINAL CandidateConstraints field, unchanged. -/
structure CausalityOrderingEvidence {kernel : KernelLaunch}
    (e : ObservedExecution kernel) (w : ConsistencyWitness) : Prop where
  programPoints : (w.graph e).uniqueProgramPoints
  asyncIdentities : (w.graph e).AsyncIdentityRules
  scStructure : (w.graph e).SCStructure
  barriers : (w.graph e).FullCTABarrierRules kernel.geometry w.barriers
  mbarriers : (w.graph e).MBarrierProtocol w.mbarriers
  mbarrierSerialization : ExecutionGraph.mbarrierCausalityCompatible w.mbarriers (w.base e)
  bulkCompletion : (w.graph e).BulkCompletionProtocol
  wgmmaGroups : (w.graph e).WgmmaGroupRules kernel.geometry w.wgmma

theorem CausalityProtocolEvidence.orderingEvidence {kernel : KernelLaunch}
    {e : ObservedExecution kernel} {w : ConsistencyWitness} (protocols : CausalityProtocolEvidence e w) :
    CausalityOrderingEvidence e w:=
  ⟨protocols.programPoints,protocols.asyncIdentities,protocols.scStructure,protocols.barriers,
    protocols.mbarriers,protocols.mbarrierSerialization,protocols.bulkCompletion,protocols.wgmma.groups⟩

theorem CandidateConstraints.causalityOrderingEvidence {kernel : KernelLaunch}
    {e : ObservedExecution kernel} {w : ConsistencyWitness} (constraints : CandidateConstraints e w) :
    CausalityOrderingEvidence e w:=constraints.causalityProtocolEvidence.orderingEvidence

instance {kernel : KernelLaunch} {e : ObservedExecution kernel} {w : ConsistencyWitness} :
    Coe (CausalityProtocolEvidence e w) (CausalityOrderingEvidence e w) where
  coe:=CausalityProtocolEvidence.orderingEvidence

instance {kernel : KernelLaunch} {e : ObservedExecution kernel} {w : ConsistencyWitness} :
    Coe (CandidateConstraints e w) (CausalityOrderingEvidence e w) where
  coe:=CandidateConstraints.causalityOrderingEvidence

#print axioms CausalityProtocolEvidence.orderingEvidence
#print axioms CandidateConstraints.causalityOrderingEvidence
end PTX.Model
