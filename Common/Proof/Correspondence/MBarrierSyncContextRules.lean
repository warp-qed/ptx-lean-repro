import Common.Proof.Correspondence.MBarrierSyncCorrespondence
import Common.PTX.MemoryModel.Consistency

namespace PTX.Model

/-- Actual mbarrier phase synchronization is already part of the public
base. Streams retain that same graph and add their actual API/cut edges. -/
theorem ConsistencyWitness.mbarrier_sw_into_base (witness : ConsistencyWitness)
    (context : ExecutionContext) (arrival waitId : Nat)
    (synchronized : (witness.graph context).mbarrierPhaseSW witness.mbarriers arrival waitId) :
    witness.base context arrival waitId := by
  have copies : (witness.graph context).copyAwareBaseCausality witness.barriers witness.mbarriers arrival waitId :=
    Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inl synchronized))))
  have matrices := (witness.graph context).copy_aware_base_subset_wgmma_base
    witness.barriers witness.mbarriers copies
  cases context with
  | single observed => exact matrices
  | stream trace plan => exact Rel.TC.edge (Or.inl matrices)

/-- Keep the SAME original22 witness, actual physical object, qualifiers,
phase observation, and base. Scope alone does not publish any copy data. -/
theorem CandidateConstraints.mbarrier_sync_correspondence (context : ExecutionContext)
    (witness : ConsistencyWitness) (checks : CandidateConstraints context witness) :
    (∀ arrival waitId,
      ((witness.graph context).mbarrierPhaseSW witness.mbarriers arrival waitId ↔
        MBarrierSyncSpecification.PhaseSynchronization (witness.graph context) witness.mbarriers arrival waitId) ∧
      (MBarrierSyncSpecification.PhaseSynchronization (witness.graph context) witness.mbarriers arrival waitId →
        witness.base context arrival waitId ∧
        ∃ object source target,(witness.graph context).mbarrier? arrival=some source ∧
          (witness.graph context).mbarrier? waitId=some target ∧
          (witness.graph context).layoutAt arrival source.address=some object ∧
          (witness.graph context).layoutAt waitId target.address=some object ∧
          source.qualifiersValid ∧ target.qualifiersValid)) ∧
    (∀ issue waitId target,(witness.graph context).mbarrier? waitId=some target →
      ((witness.graph context).bulkReleaseCompletionInScope issue waitId ↔
        MBarrierSyncSpecification.CompletionScope (witness.graph context) issue waitId)) := by
  constructor
  · intro arrival waitId
    have comparison := MBarrierSyncSpecification.phase_synchronization_iff
      (witness.graph context) witness.mbarriers arrival waitId
    refine ⟨comparison,?_⟩
    intro synchronization
    exact ⟨witness.mbarrier_sw_into_base context arrival waitId (comparison.mpr synchronization),
      MBarrierSyncSpecification.synchronized_object_and_qualifiers (witness.graph context)
        witness.mbarriers checks.mbarriers arrival waitId synchronization⟩
  · intro issue waitId target waiting
    exact MBarrierSyncSpecification.completion_scope_iff (witness.graph context) issue waitId target waiting

/-- Applicable to a single launch or an actual common stream history;
there is no per-stage replacement Consistent or selected expected Oracle. -/
theorem Consistent.mbarrier_sync_correspondence (context : ExecutionContext)
    (consistent : Consistent context) :
    ∃ witness,CandidateConstraints context witness ∧
      (∀ arrival waitId,
        ((witness.graph context).mbarrierPhaseSW witness.mbarriers arrival waitId ↔
          MBarrierSyncSpecification.PhaseSynchronization (witness.graph context) witness.mbarriers arrival waitId) ∧
        (MBarrierSyncSpecification.PhaseSynchronization (witness.graph context) witness.mbarriers arrival waitId →
          witness.base context arrival waitId)) ∧
      (∀ issue waitId target,(witness.graph context).mbarrier? waitId=some target →
        ((witness.graph context).bulkReleaseCompletionInScope issue waitId ↔
          MBarrierSyncSpecification.CompletionScope (witness.graph context) issue waitId)) := by
  obtain ⟨witness,checks⟩ := consistent.context_witness
  obtain ⟨phase,completion⟩ := checks.mbarrier_sync_correspondence context witness
  refine ⟨witness,checks,?_,completion⟩
  intro arrival waitId
  have result := phase arrival waitId
  exact ⟨result.1,fun synchronization => (result.2 synchronization).1⟩

#print axioms ConsistencyWitness.mbarrier_sw_into_base
#print axioms CandidateConstraints.mbarrier_sync_correspondence
#print axioms Consistent.mbarrier_sync_correspondence
end PTX.Model
