import Frontend.Entry
import Frontend.Fence
import Common.PTX.Syntax.Admission

namespace PTX.Model.Tests.FenceSource
open Source
theorem scopes_and_semantics_preserved :
    decodeFenceOpcode "fence.acq_rel.cta" []=.ok (.fence .acqRel .cta) ∧
    decodeFenceOpcode "fence.sc.cluster" []=.ok (.fence .sc .cluster) ∧
    decodeFenceOpcode "fence.acq_rel.gpu" []=.ok (.fence .acqRel .gpu) ∧
    decodeFenceOpcode "fence.sc.sys" []=.ok (.fence .sc .sys) := ⟨rfl,rfl,rfl,rfl⟩
theorem default_is_acq_rel :
    decodeFenceOpcode "fence.gpu" []=.ok (.fence .acqRel .gpu) := rfl
theorem proxy_domains_preserved :
    decodeFenceOpcode "fence.proxy.async" []=.ok (.proxyFence (.async .all)) ∧
    decodeFenceOpcode "fence.proxy.async.global" []=.ok (.proxyFence (.async .global)) ∧
    decodeFenceOpcode "fence.proxy.async.shared::cta" []=.ok (.proxyFence (.async .sharedCTA)) ∧
    decodeFenceOpcode "fence.proxy.async.shared::cluster" []=.ok (.proxyFence (.async .sharedCluster)) := ⟨rfl,rfl,rfl,rfl⟩
theorem alias_preserved :
    decodeFenceOpcode "fence.proxy.alias" []=.ok .aliasFence := rfl
theorem entry_dispatches_fence :
    decodeEntryOpcode ⟨[],[]⟩ [] "fence.proxy.async.shared::cta" []=
      .ok (.proxyFence (.async .sharedCTA)) := rfl
theorem unsupported_direction_rejected :
    (decodeFenceOpcode "fence.proxy.async::generic.release.sync_restrict::shared::cta.cluster" []).toOption=none := rfl
theorem tensormap_release_preserved :
    decodeFenceOpcode "fence.proxy.tensormap::generic.release.gpu" []=
      .ok (.proxyFence (.tensormapRelease .gpu)) := rfl
theorem extra_operands_rejected :
    (decodeFenceOpcode "fence.sc.gpu" [.literal "0"]).toOption=none := rfl
theorem scope_on_bidirectional_rejected :
    (decodeFenceOpcode "fence.proxy.async.gpu" []).toOption=none := rfl
theorem restriction_not_erased :
    (decodeFenceOpcode "fence.mbarrier_init.release.cluster" []).toOption=none := rfl
theorem legacy_target_semantics_not_assumed :
    (decodeFenceOpcode "membar.gl" []).toOption=none := rfl
theorem ordinary_single_direction_admitted (scope : Scope) :
    foundationOpcodeReason 1 (.fence .release scope)=none ∧
      foundationOpcodeReason 1 (.fence .acquire scope)=none := ⟨rfl,rfl⟩
theorem directional_tensormap_release_admitted :
    foundationOpcodeReason 1 (.proxyFence (.tensormapRelease .gpu))=none := rfl

theorem directional_tensormap_acquire_admitted :
    foundationOpcodeReason 1 (.proxyFence (.tensormapAcquire .gpu ⟨.register 0,0⟩))=none := rfl
theorem supported_program_admitted :
    checkFoundationProgram [⟨none,.fence .sc .gpu⟩,⟨none,.fence .acqRel .cta⟩,
      ⟨none,.aliasFence⟩,⟨none,.proxyFence (.async .sharedCTA)⟩,⟨none,.scalar .exit⟩]=.ok () := rfl
#print axioms scopes_and_semantics_preserved
#print axioms proxy_domains_preserved
#print axioms supported_program_admitted


def mapEnv : OperandEnvironment := ⟨[⟨"%map".toList,0,64⟩],[]⟩
def mapAddress : PTX.Syntax.Operand := .address [.register "%map"]

theorem tensormap_acquire_range_and_scope_preserved :
    decodeFenceOpcode "fence.proxy.tensormap::generic.acquire.cluster"
      [mapAddress,.literal "128"] mapEnv=
      .ok (.proxyFence (.tensormapAcquire .cluster ⟨.register 0,0⟩)) := rfl

theorem entry_passes_tensormap_address_environment :
    decodeEntryOpcode mapEnv [] "fence.proxy.tensormap::generic.acquire.sys"
      [mapAddress,.literal "128"]=
      .ok (.proxyFence (.tensormapAcquire .sys ⟨.register 0,0⟩)) := rfl

theorem tensormap_nonliteral_size_rejected :
    (decodeFenceOpcode "fence.proxy.tensormap::generic.acquire.gpu"
      [mapAddress,.register "%map"] mapEnv).toOption=none := rfl
theorem tensormap_wrong_size_rejected :
    (decodeFenceOpcode "fence.proxy.tensormap::generic.acquire.gpu"
      [mapAddress,.literal "64"] mapEnv).toOption=none := rfl
theorem tensormap_missing_range_rejected :
    (decodeFenceOpcode "fence.proxy.tensormap::generic.acquire.gpu" [] mapEnv).toOption=none := rfl
theorem tensormap_reversed_direction_rejected :
    (decodeFenceOpcode "fence.proxy.generic::tensormap.acquire.gpu"
      [mapAddress,.literal "128"] mapEnv).toOption=none := rfl
theorem tensormap_unknown_scope_rejected :
    (decodeFenceOpcode "fence.proxy.tensormap::generic.release.warp" [] mapEnv).toOption=none := rfl
theorem tensormap_unknown_modifier_rejected :
    (decodeFenceOpcode "fence.proxy.tensormap::generic.release.gpu.aligned" [] mapEnv).toOption=none := rfl

#print axioms tensormap_release_preserved
#print axioms tensormap_acquire_range_and_scope_preserved
#print axioms entry_passes_tensormap_address_environment
#print axioms tensormap_nonliteral_size_rejected
#print axioms tensormap_wrong_size_rejected
#print axioms tensormap_missing_range_rejected
#print axioms tensormap_reversed_direction_rejected
#print axioms tensormap_unknown_scope_rejected
#print axioms tensormap_unknown_modifier_rejected

end PTX.Model.Tests.FenceSource
