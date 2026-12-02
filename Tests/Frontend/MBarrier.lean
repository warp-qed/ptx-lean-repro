import Frontend.Entry

namespace PTX.Model.Tests.MBarrierSource
open Source
def env : OperandEnvironment :=
  ⟨[⟨"p".toList,2,1⟩,⟨"r".toList,2,32⟩,⟨"rd".toList,2,64⟩],[]⟩
def address : PTX.Syntax.Operand := .address [.literal "32"]
def pointer : MemoryOperand := ⟨.immediate (.bits 64 32),0⟩
def p0 : PTX.Syntax.Operand := .symbol "p0"
def r0 : PTX.Syntax.Operand := .symbol "r0"
def rd0 : PTX.Syntax.Operand := .symbol "rd0"

theorem default_init_layout_and_semantics :
    decodeMBarrierOpcode env "mbarrier.init.shared::cta.b64" [address,.literal "1"] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.relaxed,.cta,.initialize .v0 (.immediate (.bits 32 1))⟩) := rfl
theorem explicit_layout_v1 :
    decodeMBarrierOpcode env "mbarrier.init.layout::v1.shared.b64" [address,r0] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.relaxed,.cta,.initialize .v1 (.register 2)⟩) := rfl
theorem generic_invalidate :
    decodeMBarrierOpcode env "mbarrier.inval.b64" [address] =
      .ok (.mbarrier ⟨.generic,pointer,.relaxed,.cta,.invalidate⟩) := rfl
theorem default_arrival_count_one :
    decodeMBarrierOpcode env "mbarrier.arrive.shared.b64" [.sink,address] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.release,.cta,
        .arrive (.immediate (.bits 32 1)) false none false none⟩) := rfl
theorem arrival_return_token :
    decodeMBarrierOpcode env "mbarrier.arrive.shared.b64" [rd0,address,r0] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.release,.cta,.arrive (.register 2) false none false (some 4)⟩) := rfl
theorem expect_tx_implicit_arrival_one :
    decodeMBarrierOpcode env "mbarrier.arrive.expect_tx.release.cta.shared::cta.b64"
      [.sink,address,.literal "16"] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.release,.cta,
        .arrive (.immediate (.bits 32 1)) false (some (.immediate (.bits 32 16))) false none⟩) := rfl
theorem drop_expect_tx_documented_space_first :
    decodeMBarrierOpcode env "mbarrier.arrive_drop.expect_tx.shared::cta.relaxed.cluster.b64"
      [.sink,address,r0] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.relaxed,.cluster,
        .arrive (.immediate (.bits 32 1)) true (some (.register 2)) false none⟩) := rfl
theorem no_complete_arrival :
    decodeMBarrierOpcode env "mbarrier.arrive.noComplete.shared.b64" [rd0,address,r0] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.release,.cta,
        .arrive (.register 2) false none true (some 4)⟩) := rfl
theorem cluster_address_return_token_validated_at_runtime :
    decodeMBarrierOpcode env "mbarrier.arrive.release.cluster.shared::cluster.b64" [rd0,address] =
      .ok (.mbarrier ⟨.sharedCluster,pointer,.release,.cluster,
        .arrive (.immediate (.bits 32 1)) false none false (some 4)⟩) := rfl
theorem expect_tx_update :
    decodeMBarrierOpcode env "mbarrier.expect_tx.b64" [address,r0] =
      .ok (.mbarrier ⟨.generic,pointer,.relaxed,.cta,.expectTx (.register 2)⟩) := rfl
theorem complete_tx_explicit_relaxed :
    decodeMBarrierOpcode env "mbarrier.complete_tx.relaxed.cluster.shared::cluster.b64" [address,r0] =
      .ok (.mbarrier ⟨.sharedCluster,pointer,.relaxed,.cluster,.completeTx (.register 2)⟩) := rfl
theorem test_wait_token_width :
    decodeMBarrierOpcode env "mbarrier.test_wait.shared.b64" [p0,address,rd0] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.acquire,.cta,
        .wait .primary false (.register 4) 0 none false none⟩) := rfl
theorem try_wait_parity_time_hint_conditional :
    decodeMBarrierOpcode env "mbarrier.try_wait.parity.phase_type::conditional.relaxed.cluster.shared.b64"
      [p0,address,r0,.literal "5"] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.relaxed,.cluster,
        .wait .conditional true (.register 2) 0 none true (some (.immediate (.bits 32 5)))⟩) := rfl
theorem try_wait_default_acquire_primary :
    decodeMBarrierOpcode env "mbarrier.try_wait.parity.shared::cta.b64" [p0,address,.literal "0"] =
      .ok (.mbarrier ⟨.sharedCTA,pointer,.acquire,.cta,
        .wait .primary true (.immediate (.bits 32 0)) 0 none true none⟩) := rfl

theorem wrong_object_type_rejected :
    (decodeMBarrierOpcode env "mbarrier.init.shared.b32" [address,.literal "1"]).toOption = none := rfl
theorem duplicate_space_rejected :
    (decodeMBarrierOpcode env "mbarrier.init.shared.shared::cta.b64" [address,.literal "1"]).toOption = none := rfl
theorem duplicate_semantics_rejected :
    (decodeMBarrierOpcode env "mbarrier.arrive.release.relaxed.cta.b64" [.sink,address]).toOption = none := rfl
theorem duplicate_layout_rejected :
    (decodeMBarrierOpcode env "mbarrier.init.layout::v0.layout::v1.b64" [address,.literal "1"]).toOption = none := rfl
theorem unpaired_semantics_rejected :
    (decodeMBarrierOpcode env "mbarrier.arrive.release.b64" [.sink,address]).toOption = none := rfl
theorem unpaired_scope_rejected :
    (decodeMBarrierOpcode env "mbarrier.arrive.cluster.b64" [.sink,address]).toOption = none := rfl
theorem init_semantic_qualifier_rejected :
    (decodeMBarrierOpcode env "mbarrier.init.relaxed.cta.shared.b64" [address,.literal "1"]).toOption = none := rfl
theorem init_remote_space_rejected :
    (decodeMBarrierOpcode env "mbarrier.init.shared::cluster.b64" [address,.literal "1"]).toOption = none := rfl
theorem explicit_complete_tx_release_rejected :
    (decodeMBarrierOpcode env "mbarrier.complete_tx.release.cta.b64" [address,r0]).toOption = none := rfl
theorem no_complete_missing_count_rejected :
    (decodeMBarrierOpcode env "mbarrier.arrive.noComplete.b64" [.sink,address]).toOption = none := rfl
theorem no_complete_cluster_scope_rejected :
    (decodeMBarrierOpcode env "mbarrier.arrive.noComplete.release.cluster.b64" [.sink,address,r0]).toOption = none := rfl
theorem no_complete_and_expect_tx_rejected :
    (decodeMBarrierOpcode env "mbarrier.arrive.expect_tx.noComplete.b64" [.sink,address,r0]).toOption = none := rfl
theorem wrong_token_destination_width_rejected :
    (decodeMBarrierOpcode env "mbarrier.arrive.b64" [r0,address]).toOption = none := rfl
theorem wrong_count_width_rejected :
    (decodeMBarrierOpcode env "mbarrier.init.b64" [address,rd0]).toOption = none := rfl
theorem wait_parity_width_rejected :
    (decodeMBarrierOpcode env "mbarrier.try_wait.parity.b64" [p0,address,rd0]).toOption = none := rfl
theorem wait_token_width_rejected :
    (decodeMBarrierOpcode env "mbarrier.test_wait.b64" [p0,address,r0]).toOption = none := rfl
theorem wait_destination_width_rejected :
    (decodeMBarrierOpcode env "mbarrier.try_wait.parity.b64" [r0,address,.literal "0"]).toOption = none := rfl
theorem test_wait_time_hint_rejected :
    (decodeMBarrierOpcode env "mbarrier.test_wait.parity.b64" [p0,address,r0,.literal "5"]).toOption = none := rfl
theorem conditional_requires_parity :
    (decodeMBarrierOpcode env "mbarrier.try_wait.phase_type::conditional.b64" [p0,address,rd0]).toOption = none := rfl
theorem report_destinations_explicitly_unsupported :
    (decodeMBarrierOpcode env "mbarrier.try_wait.parity.phase_type::primary.b64"
      [.pair [p0,.symbol "p1"],.symbol "r0",address,r0]).toOption = none := rfl
theorem multicast_explicitly_unsupported :
    (decodeMBarrierOpcode env "mbarrier.arrive.shared::cluster.multicast::cluster::32b.b64"
      [.sink,address,r0]).toOption = none := rfl
theorem invalid_address_rejected :
    (decodeMBarrierOpcode env "mbarrier.init.shared.b64" [rd0,.literal "1"]).toOption = none := rfl


def returningClusterArrival : MBarrierInstruction :=
  ⟨.sharedCluster,pointer,.release,.cluster,
    .arrive (.immediate (.bits 32 1)) false none false (some 4)⟩

theorem decoded_remote_return_token_is_checked_at_runtime
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (memory : MemoryEnvironment) (oracle : Oracle) (owner : CTAId)
    (haddress : s.mbarrierAddress geometry thread memory returningClusterArrival =
      .ok ⟨.shared owner,32⟩) (hremote : owner ≠ (geometry.threadId thread).cta) :
    decodeMBarrierOpcode env "mbarrier.arrive.release.cluster.shared::cluster.b64" [rd0,address] =
      .ok (.mbarrier returningClusterArrival) ∧
    s.evalMBarrier geometry thread memory oracle returningClusterArrival =
      .error (.memory "remote mbarrier arrival cannot return a state token") := by
  refine ⟨rfl,?_⟩
  apply MachineState.explicit_mbarrier_remote_token_rejected s geometry thread memory oracle
    returningClusterArrival ⟨.shared owner,32⟩
  · decide
  · exact haddress
  · simp [MBarrierInstruction.tokenTargetValid,returningClusterArrival,hremote]



theorem decoded_false_guard_skips_object_and_oracle
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (profile : MachineProfile) (memory : MemoryEnvironment) (oracle : Oracle)
    (hrunning : s.status = .running) (hfalse : s.predicate ⟨0,true⟩ = .ok false) :
    decodeEntryInstruction env []
      (.instruction (some ("p0",true)) "mbarrier.init.shared::cta.b64" [address,.literal "1"]) =
      .ok ⟨some ⟨0,true⟩,.mbarrier
        ⟨.sharedCTA,pointer,.relaxed,.cta,.initialize .v0 (.immediate (.bits 32 1))⟩⟩ ∧
    s.step geometry thread profile memory oracle
      ⟨some ⟨0,true⟩,.mbarrier
        ⟨.sharedCTA,pointer,.relaxed,.cta,.initialize .v0 (.immediate (.bits 32 1))⟩⟩ =
      s.advance := by
  refine ⟨rfl,?_⟩
  exact MachineState.step_false_guard s geometry thread profile memory oracle ⟨0,true⟩
    (.mbarrier ⟨.sharedCTA,pointer,.relaxed,.cta,.initialize .v0 (.immediate (.bits 32 1))⟩)
    hrunning hfalse


end PTX.Model.Tests.MBarrierSource
