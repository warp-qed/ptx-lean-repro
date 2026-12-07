import Common.PTX.CausalityOrderingEvidence
import Kernels.HopperMatmul.DescriptorBootstrapForwardBaseProof
import Common.PTX.MBarrierEffectIncomingRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Reverse causality cannot jump directly into the copy's actual effect.
Its base path must first reach the SAME copy's original program issue. -/
theorem AccessPair.reverse_base_requires_own_issue
    {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    (pair : AccessPair (w.graph e)) (copy : A1CompletionEvidence e w)
    (owned : (w.graph e).asyncEffectOf copy.issue pair.writeId)
    (constraints : CausalityOrderingEvidence e w)
    (path : (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers pair.readId pair.writeId) :
    (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers pair.readId copy.issue:=by
  have prefixPath:=(w.graph e).mbarrier_store_base_passes_own_issue constraints.asyncIdentities constraints.scStructure
    w.barriers w.mbarriers pair.writeId ((geometry params).threadId (coord params 0)) pair.writeInstruction 0 1026
    pair.writeOperation pair.writeHere rfl rfl copy.issue _ _ (objectAddress params (coord params 0) 1) 2240
    copy.issueHere rfl owned pair.readId path
  rcases prefixPath with same | path
  · have noPoint:=(w.graph e).async_has_no_programPoint pair.readId _
      ((geometry params).threadId (coord params 8)) pair.readInstruction 0 8 pair.readHere rfl
    have issuePoint:=(w.graph e).async_issue_program_point copy.issue _ _ copy.issueHere
    rw [same,issuePoint] at noPoint
    cases noPoint
  · exact path

/-- One actual conflicting pair with both remaining causal obligations
attached. This theorem is conditional on the original protocols; it does
not construct their common witness or assert a race. -/
theorem A1CompletionEvidence.pair_remaining_causes
    {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    {loop : ReadLoopEvidence e.execution} (copy : A1CompletionEvidence e w)
    (read : FirstReadCompletion e w loop) (constraints : CausalityOrderingEvidence e w)
    (admitted : KernelAdmitted (kernel params profile initial)) :
    ∃ pair : AccessPair (w.graph e),pair.readId=read.id ∧
      (w.graph e).asyncEffectOf copy.issue pair.writeId ∧
      ¬(w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers pair.writeId pair.readId ∧
      ((w.graph e).wgmmaAwareCause w.barriers w.mbarriers ⟨6,4098⟩ pair.writeId pair.readId →
        (w.graph e).bulkCompletionCause w.mbarriers
          ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers) ⟨6,4098⟩ pair.writeId pair.readId ∨
        (w.graph e).bulkToWgmmaCause w.mbarriers ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers)
          ⟨6,4098⟩ pair.writeId pair.readId) ∧
      ((w.graph e).wgmmaAwareCause w.barriers w.mbarriers ⟨6,4098⟩ pair.readId pair.writeId →
        (w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers pair.readId copy.issue):=by
  obtain ⟨pair,same,owned,noBase⟩:=copy.pair_without_forward_base read constraints admitted
  refine ⟨pair,same,owned,noBase,?_,?_⟩
  · intro cause
    rcases pair.forward_cause_requires_base_or_bulk w.barriers w.mbarriers ⟨6,4098⟩ cause with base | bulk
    · exact False.elim (noBase base)
    · exact bulk
  · intro cause
    exact pair.reverse_base_requires_own_issue copy owned constraints
      (pair.reverse_cause_requires_base w.barriers w.mbarriers ⟨6,4098⟩ constraints.asyncIdentities read.operation
        (by rw [same];exact read.readOf) cause)

#print axioms AccessPair.reverse_base_requires_own_issue
#print axioms A1CompletionEvidence.pair_remaining_causes
end HopperMatmul.DescriptorBootstrap
