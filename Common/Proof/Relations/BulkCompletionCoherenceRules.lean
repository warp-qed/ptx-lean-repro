import Common.Proof.Execution.Collectives.BulkCompletionReuseRules
import Common.PTX.MemoryModel.Axioms.MemoryAxioms

namespace PTX.Model.ExecutionGraph
universe u
variable {Byte : Type u}
set_option maxHeartbeats 4000000

/-- A real async effect retains its issuing GPU thread as origin; in
particular it is in the same CTA as itself, independently of memory values. -/
theorem async_effect_same_cta_self (g : ExecutionGraph Byte) (issue effect : Nat)
    (actual : g.asyncEffectOf issue effect) : g.sameCTA effect effect := by
  obtain ⟨point,record,event,issueHere,eventHere,identity⟩:=actual
  cases origin : event.origin with
  | asynchronous issuer instruction agent slot=>
    exact ⟨event,event,issuer,issuer,eventHere,eventHere,
      by simp [origin,EventOrigin.participant],
      by simp [origin,EventOrigin.participant],rfl⟩
  | program point=>simp [origin,EventOrigin.asyncIdentity?] at identity
  | observer launch address=>simp [origin,EventOrigin.asyncIdentity?] at identity
  | boundary launch=>simp [origin,EventOrigin.asyncIdentity?] at identity

/-- A successful acquiring completion cannot observe a bulk write whose own
issue is still after that wait in program order. Otherwise the real
wait -> issue -> data suffix, joined to that same write's completion,
would make the write causally precede itself. Coherence and its existing
irreflexivity reject this cycle. No NTA, SC schedule, issue->complete
control edge or expected phase is assumed. -/
theorem bulk_acquiring_wait_not_before_own_issue (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (matching : MBarrierMatching)
    (laws : g.toByteGraph.EnabledMemoryLaws g.po (g.wgmmaAwareCause barriers matching))
    (byte : PhysicalByte) (value : Byte) (effect waitId issue : Nat)
    (address : ByteAddress)
    (acquired : g.bulkAcquiringCompletion matching effect waitId)
    (write : g.toByteGraph.writes effect byte value)
    (access : g.accessesAddress effect address byte)
    (asyncProxy : g.memoryProxy effect .async)
    (ownData : g.asyncIssueOrder issue effect) :
    ¬ g.po waitId issue := by
  intro before
  have selfCause:=g.bulk_buffer_reuse_after_acquire barriers matching byte
    effect waitId issue effect address acquired access access
    asyncProxy asyncProxy (g.async_effect_same_cta_self issue effect ownData.1) before ownData
  have selfCoherence:=laws.coherence effect effect byte value value write write selfCause
  exact laws.coherenceStructure.1 byte (.event effect) selfCoherence

#print axioms async_effect_same_cta_self
#print axioms bulk_acquiring_wait_not_before_own_issue
end PTX.Model.ExecutionGraph
