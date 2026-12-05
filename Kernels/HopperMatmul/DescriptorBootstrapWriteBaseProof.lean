import Kernels.HopperMatmul.DescriptorBootstrapOwnedWriteProof
import Common.PTX.BaseCausalityPathRules
namespace HopperMatmul.DescriptorBootstrap
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

/-- On the actual source copy,every outgoing base path must first reach
this launch's kernelEnd. The remaining boundary suffix is still explicit;
this theorem does not claim that the full path is impossible. -/
theorem A1CompletionEvidence.owned_write_base_passes_end
    {profile : MachineProfile} {initial : InitialMemory}
    {e : ObservedExecution (kernel params profile initial)} {w : ConsistencyWitness}
    (evidence : A1CompletionEvidence e w) (identities : (w.graph e).AsyncIdentityRules)
    (sc : (w.graph e).SCStructure) :
    ∃ (id : Nat) (access : MemoryAccess SymbolicByte),
      access.footprint.space=.shared ((geometry params).threadId (coord params 0)).cta ∧
      access.footprint.base=4096 ∧ access.footprint.size=4 ∧
      (w.graph e).event? id=some
        ⟨.asynchronous ((geometry params).threadId (coord params 0)) evidence.state.instruction 0 1026,
          .memory ⟨.gpuThread ((geometry params).threadId (coord params 0)),.store,
            ⟨.weak,none,.async⟩,none,some access⟩⟩ ∧
      (w.graph e).asyncEffectOf evidence.issue id ∧
      ∀ last,(w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers id last →
        ∃ finish boundary launch,(w.graph e).event? finish=some boundary ∧ boundary.origin=.boundary launch ∧
          boundary.kind=.boundary .kernelEnd ∧ ((geometry params).threadId (coord params 0)).launch=launch ∧
          Rel.optional ((w.graph e).wgmmaAwareBaseCausality w.barriers w.mbarriers) finish last:=by
  obtain ⟨id,access,space,base,size,here,owned⟩:=evidence.owned_write
  refine ⟨id,access,space,base,size,here,owned,?_⟩
  intro last path
  exact (w.graph e).mbarrier_write_base_passes_kernel_end identities sc w.barriers w.mbarriers id
    ((geometry params).threadId (coord params 0)) evidence.state.instruction 0 1026 _ here rfl rfl
    evidence.issue _ _ (objectAddress params (coord params 0) 1) 2240 evidence.issueHere rfl owned last path

#print axioms A1CompletionEvidence.owned_write_base_passes_end
end HopperMatmul.DescriptorBootstrap
