import Frontend.Entry
import Frontend.Fence
import Common.PTX.Admission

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
theorem unsupported_tensormap_rejected :
    (decodeFenceOpcode "fence.proxy.tensormap::generic.release.gpu" []).toOption=none := rfl
theorem extra_operands_rejected :
    (decodeFenceOpcode "fence.sc.gpu" [.literal "0"]).toOption=none := rfl
theorem scope_on_bidirectional_rejected :
    (decodeFenceOpcode "fence.proxy.async.gpu" []).toOption=none := rfl
theorem restriction_not_erased :
    (decodeFenceOpcode "fence.mbarrier_init.release.cluster" []).toOption=none := rfl
theorem legacy_target_semantics_not_assumed :
    (decodeFenceOpcode "membar.gl" []).toOption=none := rfl
theorem restricted_fence_not_admitted :
    foundationOpcodeReason 1 (.fence .release .cluster)≠none := by decide
theorem directional_tensormap_not_admitted :
    foundationOpcodeReason 1 (.proxyFence (.tensormapRelease .gpu))≠none := by decide
theorem supported_program_admitted :
    checkFoundationProgram [⟨none,.fence .sc .gpu⟩,⟨none,.fence .acqRel .cta⟩,
      ⟨none,.aliasFence⟩,⟨none,.proxyFence (.async .sharedCTA)⟩,⟨none,.scalar .exit⟩]=.ok () := rfl
#print axioms scopes_and_semantics_preserved
#print axioms proxy_domains_preserved
#print axioms supported_program_admitted
end PTX.Model.Tests.FenceSource
