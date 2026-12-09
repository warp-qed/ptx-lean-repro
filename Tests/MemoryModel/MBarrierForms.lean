import Common.PTX.Semantics.MBarrierMachine
import Common.PTX.MemoryModel.Protocols.BulkCompletion

namespace PTX.Tests.MBarrierForms
open PTX.Model

def pointer : MemoryOperand := ⟨.immediate (.bits 64 0),0⟩
def explicitCompletion (semantics : MemorySemantics) (scope : Scope) : MBarrierInstruction :=
  ⟨.sharedCTA,pointer,semantics,scope,.completeTx (.immediate (.bits 32 16))⟩

theorem explicit_complete_tx_relaxed_cta_valid :
    (explicitCompletion .relaxed .cta).formValid := by decide

theorem explicit_complete_tx_relaxed_cluster_valid :
    (explicitCompletion .relaxed .cluster).formValid := by decide

theorem explicit_complete_tx_release_invalid :
    ¬ (explicitCompletion .release .cluster).formValid := by decide

theorem explicit_complete_tx_gpu_scope_invalid :
    ¬ (explicitCompletion .relaxed .gpu).formValid := by decide

theorem internal_complete_tx_release_still_valid (address : ByteAddress) :
    (MBarrierRecord.mk address .release .cluster
      (.update (.completeTx 16) none)).qualifiersValid := by
  exact ⟨Or.inr rfl,Or.inl rfl,rfl⟩

theorem explicit_release_complete_tx_cannot_emit_events
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) :
    s.evalMBarrier geometry thread environment oracle
      (explicitCompletion .release .cluster) =
        .error (.memory "illegal explicit mbarrier instruction form") :=
  s.explicit_mbarrier_invalid_form geometry thread environment oracle
    (explicitCompletion .release .cluster) explicit_complete_tx_release_invalid

def initSpec (scope : Scope) (space : AddressSpace) : MBarrierInstruction :=
  ⟨space,pointer,.relaxed,scope,.initialize .v0 (.immediate (.bits 32 1))⟩

theorem initialize_generic_local_form_valid :
    (initSpec .cta .generic).formValid := by decide

theorem initialize_cluster_qualifier_invalid :
    ¬ (initSpec .cluster .sharedCTA).formValid := by decide

theorem initialize_cluster_state_space_invalid :
    ¬ (initSpec .cta .sharedCluster).formValid := by decide

def noCompleteArrival (semantics : MemorySemantics) (scope : Scope)
    (space : AddressSpace) (tx : Option Operand := none) : MBarrierInstruction :=
  ⟨space,pointer,semantics,scope,
    .arrive (.immediate (.bits 32 1)) false tx true (some 0)⟩

theorem noComplete_release_cta_valid :
    (noCompleteArrival .release .cta .sharedCTA).formValid := by decide

theorem noComplete_relaxed_invalid :
    ¬ (noCompleteArrival .relaxed .cta .sharedCTA).formValid := by decide

theorem noComplete_cluster_scope_invalid :
    ¬ (noCompleteArrival .release .cluster .sharedCTA).formValid := by decide

theorem noComplete_cluster_state_space_invalid :
    ¬ (noCompleteArrival .release .cta .sharedCluster).formValid := by decide

theorem noComplete_expect_tx_combination_invalid :
    ¬ (noCompleteArrival .release .cta .sharedCTA
      (some (.immediate (.bits 32 16)))).formValid := by decide

def tokenArrival (dst : Option Register) : MBarrierInstruction :=
  ⟨.generic,pointer,.release,.cluster,
    .arrive (.immediate (.bits 32 1)) false none false dst⟩

theorem local_arrival_can_return_token (issuer : ThreadId) (offset : BitVec 64) :
    (tokenArrival (some 0)).tokenTargetValid issuer ⟨.shared issuer.cta,offset⟩ :=
  Or.inr rfl

theorem remote_arrival_with_sink_has_no_token (issuer : ThreadId) (address : ByteAddress) :
    (tokenArrival none).tokenTargetValid issuer address := Or.inl rfl

theorem remote_arrival_cannot_return_token (issuer : ThreadId) (owner : CTAId)
    (offset : BitVec 64) (hne : owner ≠ issuer.cta) :
    ¬ (tokenArrival (some 0)).tokenTargetValid issuer ⟨.shared owner,offset⟩ := by
  rintro (h | h)
  · cases h
  · exact hne (MemorySpace.shared.inj h)

theorem generic_remote_token_is_rejected_after_address_resolution
    (s : MachineState) (geometry : LaunchGeometry) (thread : ThreadCoord geometry)
    (environment : MemoryEnvironment) (oracle : Oracle) (owner : CTAId)
    (offset : BitVec 64) (hne : owner ≠ (geometry.threadId thread).cta)
    (haddress : s.mbarrierAddress geometry thread environment (tokenArrival (some 0)) =
      .ok ⟨.shared owner,offset⟩) :
    s.evalMBarrier geometry thread environment oracle (tokenArrival (some 0)) =
      .error (.memory "remote mbarrier arrival cannot return a state token") := by
  apply s.explicit_mbarrier_remote_token_rejected geometry thread environment oracle
    (tokenArrival (some 0)) ⟨.shared owner,offset⟩
  · decide
  · exact haddress
  · exact remote_arrival_cannot_return_token _ _ _ hne


def waitSpec (space : AddressSpace) (phase : MBarrierPhaseKind) (parity : Bool)
    (report : Option (Register × Register) := none) : MBarrierInstruction :=
  ⟨space,pointer,.acquire,.cta,
    .wait phase parity (.immediate (.bits 32 0)) 0 report false none⟩

theorem wait_shared_cluster_qualifier_invalid :
    ¬ (waitSpec .sharedCluster .primary true).formValid := by decide

theorem conditional_wait_requires_parity :
    ¬ (waitSpec .sharedCTA .conditional false).formValid := by decide

theorem conditional_parity_wait_valid :
    (waitSpec .sharedCTA .conditional true).formValid := by decide

theorem primary_wait_with_report_valid :
    (waitSpec .sharedCTA .primary true (some (1,2))).formValid := by decide

theorem object_in_another_cluster_is_rejected (spec : MBarrierInstruction)
    (issuer : ThreadId) (owner : CTAId) (hne : owner.cluster ≠ issuer.cta.cluster) :
    ¬ spec.targetOwnerValid issuer owner := fun h => hne h.1

theorem local_wait_owner_valid (issuer : ThreadId) :
    (waitSpec .sharedCTA .primary true).targetOwnerValid issuer issuer.cta := ⟨rfl,rfl⟩

theorem noComplete_cannot_use_remote_object (issuer : ThreadId) (owner : CTAId)
    (hne : owner ≠ issuer.cta) :
    ¬ (noCompleteArrival .release .cta .generic).targetOwnerValid issuer owner := by
  intro h
  exact hne (h.2 rfl)

theorem init_cannot_use_remote_object (issuer : ThreadId) (owner : CTAId)
    (hne : owner ≠ issuer.cta) :
    ¬ (initSpec .cta .generic).targetOwnerValid issuer owner := fun h => hne h.2

theorem remote_complete_tx_owner_in_same_cluster_valid (issuer : ThreadId) (owner : CTAId)
    (hcluster : owner.cluster = issuer.cta.cluster) :
    (explicitCompletion .relaxed .cluster).targetOwnerValid issuer owner :=
  ⟨hcluster,True.intro⟩

theorem remote_arrival_owner_in_same_cluster_valid (issuer : ThreadId) (owner : CTAId)
    (hcluster : owner.cluster = issuer.cta.cluster) :
    (tokenArrival none).targetOwnerValid issuer owner := by
  refine ⟨hcluster,?_⟩
  intro h
  cases h

end PTX.Tests.MBarrierForms
