import Frontend.Bulk

set_option maxRecDepth 4096

namespace PTX.Model.Tests.BulkSource
open Source

def env : OperandEnvironment :=
  ⟨[⟨"%r".toList,6,32⟩,⟨"%rd".toList,2,64⟩,⟨"%p".toList,1,1⟩],[]⟩
def address (name : String) : PTX.Syntax.Operand := .address [.register name]
def args : List PTX.Syntax.Operand :=
  [address "%r0",address "%rd0",.register "%r2",address "%r1"]
def spec : BulkCopyInstruction :=
  ⟨.globalToCluster,.weak,⟨.register 6,0⟩,⟨.register 0,0⟩,.register 2,
    some (.sharedCluster,⟨.register 1,0⟩),none⟩
def incoming : String := "cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes"

theorem incoming_bulk_source :
    decodeCopyOpcode env incoming args = .ok (.bulkCopy spec) := rfl

theorem explicit_weak_preserved :
    decodeCopyOpcode env
      "cp.async.bulk.weak.shared::cluster.global.mbarrier::complete_tx::bytes" args =
      .ok (.bulkCopy spec) := rfl

theorem incoming_cta_ownership_space :
    decodeCopyOpcode env
      "cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes" args =
      .ok (.bulkCopy {spec with route := .globalToCTA,barrier := some (.sharedCTA,⟨.register 1,0⟩)}) := rfl

theorem strong_bulk_scope_preserved :
    decodeCopyOpcode env
      "cp.async.bulk.relaxed.gpu.shared::cluster.global.mbarrier::complete_tx::bytes.b128" args =
      .ok (.bulkCopy {spec with semantics := .relaxed .gpu}) := rfl

theorem strong_bulk_cluster_scope_preserved :
    decodeCopyOpcode env
      "cp.async.bulk.relaxed.cluster.shared::cluster.global.mbarrier::complete_tx::bytes.b128" args =
      .ok (.bulkCopy {spec with semantics := .relaxed .cluster}) := rfl

theorem bulk_cache_policy_retained :
    decodeCopyOpcode env (incoming ++ ".L2::cache_hint") (args ++ [.register "%rd1"]) =
      .ok (.bulkCopy {spec with cachePolicy := some (.register 7)}) := rfl

theorem outgoing_uses_bulk_group :
    decodeCopyOpcode env "cp.async.bulk.global.shared::cta.bulk_group"
      [address "%rd0",address "%r0",.register "%r2"] =
      .ok (.bulkCopy ⟨.ctaToGlobal,.weak,⟨.register 0,0⟩,⟨.register 6,0⟩,
        .register 2,none,none⟩) := rfl

theorem remote_shared_route_retained :
    decodeCopyOpcode env
      "cp.async.bulk.shared::cluster.shared::cta.mbarrier::complete_tx::bytes"
      [address "%r0",address "%r3",.register "%r2",address "%r1"] =
      .ok (.bulkCopy {spec with route := .ctaToCluster,source := ⟨.register 3,0⟩}) := rfl

theorem full_bulk_wait_is_control :
    decodeCopyOpcode env "cp.async.bulk.wait_group" [.literal "0"] =
      .ok (.asyncWait ⟨.bulkCopy,0,.full⟩) := rfl

theorem read_bulk_wait_is_control :
    decodeCopyOpcode env "cp.async.bulk.wait_group.read" [.literal "0"] =
      .ok (.asyncWait ⟨.bulkCopy,0,.read⟩) := rfl

theorem incoming_requires_mbarrier_operand :
    (decodeCopyOpcode env incoming (args.take 3)).toOption = none := rfl

theorem incoming_rejects_bulk_group_mechanism :
    (decodeCopyOpcode env "cp.async.bulk.shared::cluster.global.bulk_group" args).toOption =
      none := rfl

theorem outgoing_rejects_mbarrier_mechanism :
    (decodeCopyOpcode env "cp.async.bulk.global.shared::cta.mbarrier::complete_tx::bytes" args).toOption =
      none := rfl

theorem strong_bulk_requires_type :
    (decodeCopyOpcode env
      "cp.async.bulk.relaxed.gpu.shared::cluster.global.mbarrier::complete_tx::bytes" args).toOption =
      none := rfl

theorem strong_bulk_rejects_scalar_type :
    (decodeCopyOpcode env
      "cp.async.bulk.relaxed.gpu.shared::cluster.global.mbarrier::complete_tx::bytes.b32" args).toOption =
      none := rfl

theorem shared_to_shared_rejects_gpu_scope :
    (decodeCopyOpcode env
      "cp.async.bulk.relaxed.gpu.shared::cluster.shared::cta.mbarrier::complete_tx::bytes.b128" args).toOption =
      none := rfl

theorem weak_bulk_rejects_explicit_scope :
    (decodeCopyOpcode env
      "cp.async.bulk.weak.gpu.shared::cluster.global.mbarrier::complete_tx::bytes" args).toOption =
      none := rfl

theorem multicast_does_not_silently_become_unicast :
    (decodeCopyOpcode env (incoming ++ ".multicast::cluster") (args ++ [.register "%r5"])).toOption =
      none := rfl

theorem report_on_does_not_silently_disappear :
    (decodeCopyOpcode env (incoming ++ ".mbarrier::report::validity::per_element::ff") args).toOption =
      none := rfl

theorem ignore_oob_does_not_silently_disappear :
    (decodeCopyOpcode env (incoming ++ ".ignore_oob") args).toOption = none := rfl

def tensor : PTX.Syntax.Operand :=
  .address [.register "%rd0",.vector [.register "%r3",.register "%r4"]]
def tensorArgs : List PTX.Syntax.Operand := [address "%r0",tensor,address "%r1"]
def tensorOpcode : String :=
  "cp.async.bulk.tensor.2d.shared::cluster.global.mbarrier::complete_tx::bytes"
def tensorSpec : Tma2DInstruction :=
  ⟨⟨.register 6,0⟩,.register 3,.register 4,⟨.register 0,0⟩,.sharedCluster,
    ⟨.register 1,0⟩,.sharedCluster,none⟩

theorem tensor_source_and_coordinates_preserved :
    decodeCopyOpcode env tensorOpcode tensorArgs = .ok (.tma2D tensorSpec) := rfl

theorem tensor_tile_and_single_cta_group_preserved :
    decodeCopyOpcode env (tensorOpcode ++ ".tile.cta_group::1") tensorArgs =
      .ok (.tma2D tensorSpec) := rfl

theorem tensor_cta_destination_and_barrier_local :
    decodeCopyOpcode env
      "cp.async.bulk.tensor.2d.shared::cta.global.mbarrier::complete_tx::bytes" tensorArgs =
      .ok (.tma2D {tensorSpec with destinationSpace := .sharedCTA,barrierSpace := .sharedCTA}) := rfl

theorem tensor_predication_preserved :
    decodeCopyInstruction env (.instruction (some ("%p0",false)) tensorOpcode tensorArgs) =
      .ok ⟨some ⟨8,false⟩,.tma2D tensorSpec⟩ := rfl

theorem tensor_cache_policy_preserved :
    decodeCopyOpcode env (tensorOpcode ++ ".L2::cache_hint")
      (tensorArgs ++ [.register "%rd1"]) =
      .ok (.tma2D {tensorSpec with cachePolicy := some (.register 7)}) := rfl

theorem tensor_wrong_rank_rejected :
    (decodeCopyOpcode env
      "cp.async.bulk.tensor.3d.shared::cluster.global.mbarrier::complete_tx::bytes" tensorArgs).toOption =
      none := rfl

theorem tensor_cta_pair_not_accepted_by_single_group_backend :
    (decodeCopyOpcode env (tensorOpcode ++ ".cta_group::2") tensorArgs).toOption = none := rfl

theorem tensor_duplicate_mode_rejected :
    (decodeCopyOpcode env (tensorOpcode ++ ".tile.tile") tensorArgs).toOption = none := rfl

theorem tensor_im2col_not_silently_tiled :
    (decodeCopyOpcode env (tensorOpcode ++ ".im2col") tensorArgs).toOption = none := rfl

theorem tensor_coordinate_width_checked :
    (decodeCopyOpcode env tensorOpcode
      [address "%r0",.address [.register "%rd0",
        .vector [.register "%rd1",.register "%r4"]],address "%r1"]).toOption = none := rfl

theorem tensor_coordinate_count_checked :
    (decodeCopyOpcode env tensorOpcode
      [address "%r0",.address [.register "%rd0",.vector [.register "%r3"]],address "%r1"]).toOption =
      none := rfl

theorem tensor_descriptor_required :
    (decodeCopyOpcode env tensorOpcode
      [address "%r0",.address [.vector [.register "%r3",.register "%r4"]],address "%r1"]).toOption =
      none := rfl

theorem tensor_bulk_group_mechanism_rejected :
    (decodeCopyOpcode env "cp.async.bulk.tensor.2d.shared::cluster.global.bulk_group"
      tensorArgs).toOption = none := rfl

theorem tensor_outgoing_route_rejected :
    (decodeCopyOpcode env "cp.async.bulk.tensor.2d.global.shared::cta.bulk_group"
      tensorArgs).toOption = none := rfl

/-- The decoded incoming tensor opcode uses the backend's shared event
assembly. Descriptor-read group completion and data complete-tx remain
distinct, for every descriptor/map payload and every data-effect list.
This is a component correspondence fact, not full execution admission. -/
theorem decoded_tensor_completion_domains (issuer : ThreadId) (instruction : Nat)
    (barrier : ByteAddress) (map : TensorMap2D) (read : Event SymbolicByte)
    (effects : List (Event SymbolicByte)) :
    decodeCopyOpcode env tensorOpcode tensorArgs = .ok (.tma2D tensorSpec) ∧
    (tma2DEvents issuer instruction barrier map read effects)[0]? =
      some ⟨.program ⟨issuer,instruction,0,0⟩,
        .asyncIssue ⟨⟨issuer,instruction,0⟩,.mbarrier barrier map.transferBytes⟩⟩ ∧
    (tma2DEvents issuer instruction barrier map read effects)[1]? =
      some ⟨.program ⟨issuer,instruction,1,0⟩,
        .asyncIssue ⟨⟨issuer,instruction,1⟩,.group .bulkCopy⟩⟩ ∧
    (tma2DEvents issuer instruction barrier map read effects).getLast? =
      some ⟨.asynchronous issuer instruction 0 (2*map.elements+1),
        .mbarrier ⟨barrier,.release,.cluster,.update (.completeTx map.transferBytes) none⟩⟩ :=
  ⟨tensor_source_and_coordinates_preserved,tma2DEvents_data_issue ..,
    tma2DEvents_descriptor_issue ..,tma2DEvents_complete_tx ..⟩

end PTX.Model.Tests.BulkSource
