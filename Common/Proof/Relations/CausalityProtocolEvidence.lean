import Common.PTX.MemoryModel.ComponentConsistency
namespace PTX.Model

/-- Proof evidence sufficient for the actual causality argument. Every field
is an ORIGINAL component predicate on the SAME graph/witness. This record
omits memory axioms and is not an acceptance predicate or Consistent API.
Final consistency still requires all22 original CandidateConstraints fields.
Its purpose is noncircular construction:derive the noMixed guard failure
before constructing the separate conditional memory-axiom field. -/
structure CausalityProtocolEvidence {kernel : KernelLaunch}
    (e : ObservedExecution kernel) (w : ConsistencyWitness) : Prop where
  programPoints : (w.graph e).uniqueProgramPoints
  asyncIdentities : (w.graph e).AsyncIdentityRules
  scStructure : (w.graph e).SCStructure
  barriers : (w.graph e).FullCTABarrierRules kernel.geometry w.barriers
  mbarriers : (w.graph e).MBarrierProtocol w.mbarriers
  mbarrierSerialization : ExecutionGraph.mbarrierCausalityCompatible w.mbarriers (w.base e)
  bulkCompletion : (w.graph e).BulkCompletionProtocol
  wgmma : (w.graph e).WgmmaProtocol e.execution w.wgmma w.wgmmaControls (w.cause e)

/-- Reuse all existing full-constraint proofs through a projection. The
reverse direction is deliberately absent:8 fields do not imply Consistent. -/
theorem CandidateConstraints.causalityProtocolEvidence {kernel : KernelLaunch}
    {e : ObservedExecution kernel} {w : ConsistencyWitness} (constraints : CandidateConstraints e w) :
    CausalityProtocolEvidence e w:=
  ⟨constraints.programPoints,constraints.asyncIdentities,constraints.scStructure,
    constraints.barriers,constraints.mbarriers,constraints.mbarrierSerialization,
    constraints.bulkCompletion,constraints.wgmma⟩

instance {kernel : KernelLaunch} {e : ObservedExecution kernel} {w : ConsistencyWitness} :
    Coe (CandidateConstraints e w) (CausalityProtocolEvidence e w) where
  coe := CandidateConstraints.causalityProtocolEvidence

#print axioms CandidateConstraints.causalityProtocolEvidence
end PTX.Model
