import Common.PTX.CausalityOrderingEvidence
import Kernels.HopperMatmul.DescriptorBootstrapEndOrderProof
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- Construct the actually conflicting pair using the source copy's own
issue and the first multiply's own group completion. Under the unchanged
protocols there is NO forward base path. The nontransitive TMA publication
alternative and reverse base path remain separate obligations. -/
theorem A1CompletionEvidence.pair_without_forward_base
    {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    {loop : ReadLoopEvidence e.execution} (copy : A1CompletionEvidence e w)
    (read : FirstReadCompletion e w loop) (constraints : CausalityOrderingEvidence e w)
    (admitted : KernelAdmitted (kernel params profile initial)) :
    ∃ pair : AccessPair (w.graph e),pair.readId=read.id ∧
      (w.graph e).asyncEffectOf copy.issue pair.writeId ∧
      ¬(w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers pair.writeId pair.readId:=by
  obtain ⟨id,access,space,base,size,here,owned,passes⟩:=copy.owned_write_base_passes_end
    constraints.asyncIdentities constraints.scStructure
  let pair : AccessPair (w.graph e):=
    ⟨id,read.id,copy.state.instruction,31,access,read.access,here,read.here,
      space,read.space,base,read.base,size,read.size⟩
  refine ⟨pair,rfl,owned,?_⟩
  intro path
  obtain ⟨finish,boundary,launch,endHere,endOrigin,endKind,sameLaunch,rest⟩:=passes read.id path
  have sameReadLaunch : ((geometry params).threadId (coord params 8)).launch=launch:=by
    have same : ((geometry params).threadId (coord params 8)).launch=
        ((geometry params).threadId (coord params 0)).launch:=by decide
    exact same.trans sameLaunch
  rcases rest with equal | suffix
  · have boundaryEq : boundary=MachineState.wgmmaReadEvent ((geometry params).threadId (coord params 8)) 31 8 read.access:=
      Option.some.inj (endHere.symm.trans (by rw [equal];exact read.here))
    rw [boundaryEq] at endOrigin
    cases endOrigin
  · exact read.no_base_from_end constraints admitted finish boundary launch endHere endOrigin endKind sameReadLaunch suffix

/-- The forward cause,if any,must now be supplied by the ORIGINAL actual
TMA acquiring-completion publication. No alternative is silently removed. -/
theorem A1CompletionEvidence.pair_forward_cause_requires_bulk
    {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    {loop : ReadLoopEvidence e.execution} (copy : A1CompletionEvidence e w)
    (read : FirstReadCompletion e w loop) (constraints : CausalityOrderingEvidence e w)
    (admitted : KernelAdmitted (kernel params profile initial)) :
    ∃ pair : AccessPair (w.graph e),pair.readId=read.id ∧
      (w.graph e).asyncEffectOf copy.issue pair.writeId ∧
      ((w.graph e).wgmmaAwareCause w.barriers w.mbarriers ⟨6,4098⟩ pair.writeId pair.readId →
        (w.graph e).bulkCompletionCause w.mbarriers
          ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers) ⟨6,4098⟩ pair.writeId pair.readId ∨
        (w.graph e).bulkToWgmmaCause w.mbarriers
          ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers) ⟨6,4098⟩ pair.writeId pair.readId):=by
  obtain ⟨pair,same,owned,noBase⟩:=copy.pair_without_forward_base read constraints admitted
  refine ⟨pair,same,owned,?_⟩
  intro cause
  rcases pair.forward_cause_requires_base_or_bulk w.barriers w.mbarriers ⟨6,4098⟩ cause with base | bulk
  · exact False.elim (noBase base)
  · exact bulk

#print axioms A1CompletionEvidence.pair_without_forward_base
#print axioms A1CompletionEvidence.pair_forward_cause_requires_bulk
end HopperMatmul.DescriptorBootstrap
