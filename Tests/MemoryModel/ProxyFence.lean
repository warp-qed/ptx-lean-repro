import Common.PTX.Execution.RegisterAccess

namespace PTX.Tests.ProxyFence
open PTX.Model

def cta : CTAId := ⟨⟨0, 0, 1⟩, 2⟩
def thread : ThreadId := ⟨cta, 0, ⟨0, by decide⟩⟩

theorem async_fence_is_bidirectional :
    (asyncProxyFence .sharedCTA thread).permits .generic .async ∧
      (asyncProxyFence .sharedCTA thread).permits .async .generic :=
  async_proxy_fence_has_both_directions .sharedCTA thread

theorem async_fence_has_no_invented_scope :
    (asyncProxyFence .sharedCTA thread).scope = none := rfl

theorem shared_cta_covers_own_storage :
    (asyncProxyFence .sharedCTA thread).coversAddress ⟨.shared cta, 16⟩ := by decide

theorem shared_cta_excludes_global_storage :
    ¬ (asyncProxyFence .sharedCTA thread).coversAddress ⟨.global 0, 16⟩ :=
  shared_cta_proxy_fence_excludes_global thread 0 16

theorem shared_cta_excludes_other_cta :
    ¬ (asyncProxyFence .sharedCTA thread).coversAddress ⟨.shared ⟨cta.cluster, 3⟩, 16⟩ := by decide

theorem shared_cluster_covers_remote_cta_in_cluster :
    (asyncProxyFence .sharedCluster thread).coversAddress
      ⟨.shared ⟨cta.cluster, 3⟩, 16⟩ := by decide

theorem shared_cluster_excludes_other_cluster :
    ¬ (asyncProxyFence .sharedCluster thread).coversAddress
      ⟨.shared ⟨⟨0, 0, 4⟩, 3⟩, 16⟩ := by decide

theorem unqualified_async_fence_covers_global :
    (asyncProxyFence .all thread).coversAddress ⟨.global 0, 16⟩ := by decide

def directional : ProxyFence :=
  ⟨.generic, .tensormap, .release, some .gpu, .global 0, none⟩

theorem directional_fence_does_not_reverse :
    directional.permits .generic .tensormap ∧
      ¬ directional.permits .tensormap .generic := by decide

def ranged : ProxyFence :=
  { directional with
    mode := .acquire
    range := some ⟨.global 0, 128, 128, by decide, by decide⟩ }

theorem tensor_map_range_includes_last_byte :
    ranged.coversAddress ⟨.global 0, 255⟩ := by decide

theorem tensor_map_range_excludes_next_byte :
    ¬ ranged.coversAddress ⟨.global 0, 256⟩ := by decide

theorem tensor_map_acquire_reads_runtime_pointer :
    (Opcode.proxyFence (.tensormapAcquire .gpu ⟨.register 7, 0⟩)).registerFootprint =
      ⟨[7], []⟩ := rfl

end PTX.Tests.ProxyFence
