import Common.PTX.MemoryModel.Protocols.BulkCompletion
import Common.PTX.Semantics.Tma2D

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

/-- The two actual issue records of an incoming TMA share their issuing
thread/instruction, but data (agent 0) uses mbarrier and the descriptor read
(agent 1) has an optional bulk-group completion path. -/
def tmaDescriptorReadOf (g : ExecutionGraph Byte) (dataIssue read : Nat) : Prop :=
  ∃ point dataRecord address bytes descriptorIssue descriptorPoint descriptorRecord memory,
    g.asyncIssue? dataIssue = some (point,dataRecord) ∧
    dataRecord.identity.agent = 0 ∧ dataRecord.completion = .mbarrier address bytes ∧
    g.asyncIssue? descriptorIssue = some (descriptorPoint,descriptorRecord) ∧
    descriptorRecord.identity = {dataRecord.identity with agent := 1} ∧
    descriptorRecord.completion = .group .bulkCopy ∧
    g.asyncEffectOf descriptorIssue read ∧
    g.memory? read = some memory ∧ memory.kind = .load ∧
    memory.attributes.proxy = .tensormap ∧ memory.read.isSome ∧ memory.write = none

/-- Completing the data transfer necessarily completes its descriptor read,
too. Publication still requires the actual successful, scoped acquiring
mbarrier wait; a mere issue, group wait or unrelated phase is insufficient. -/
def tmaDescriptorAcquiringCompletion (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (read waitId : Nat) : Prop :=
  ∃ dataIssue record,
    g.tmaDescriptorReadOf dataIssue read ∧
    g.observesBulkCompletion matching dataIssue waitId ∧
    g.bulkReleaseCompletionInScope dataIssue waitId ∧
    g.mbarrier? waitId = some record ∧ record.hasAcquire = true

/-- Read-completion/reuse order only. This never refreshes a future tensor-map
read after a generic write, nor introduces a transitive data-to-control BC edge. -/
def tmaDescriptorCompletionCause (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (base : Rel Nat) (byte : PhysicalByte) (read destination : Nat) : Prop :=
  ∃ waitId ar ad,
    g.tmaDescriptorAcquiringCompletion matching read waitId ∧
    g.accessesAddress read ar byte ∧ g.accessesAddress destination ad byte ∧
    g.memoryProxy destination .generic ∧
    g.genericProxyLeg base waitId destination ar ad

theorem tma_descriptor_completion_has_actual_read (g : ExecutionGraph Byte)
    (dataIssue read : Nat) (h : g.tmaDescriptorReadOf dataIssue read) :
    ∃ issue point record memory,
      g.asyncIssue? issue = some (point,record) ∧
      record.identity.agent = 1 ∧ record.completion = .group .bulkCopy ∧
      g.asyncEffectOf issue read ∧ g.memory? read = some memory ∧
      memory.kind = .load ∧ memory.attributes.proxy = .tensormap := by
  obtain ⟨_,dataRecord,_,_,issue,point,record,memory,_,_,_,hi,hid,hgroup,
    heffect,hm,hload,hproxy,_,_⟩ := h
  refine ⟨issue,point,record,memory,hi,?_,hgroup,heffect,hm,hload,hproxy⟩
  rw [hid]

theorem tma_descriptor_completion_wait_success (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (read waitId : Nat)
    (h : g.tmaDescriptorAcquiringCompletion matching read waitId) :
    ∃ record wait, g.mbarrier? waitId = some record ∧
      record.operation = .wait wait ∧ wait.success = true := by
  obtain ⟨issue,_,_,hobserved,_⟩ := h
  exact g.bulk_completion_wait_is_true matching issue waitId hobserved

theorem tma_descriptor_completion_requires_acquire (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (read waitId : Nat)
    (h : g.tmaDescriptorAcquiringCompletion matching read waitId) :
    ∃ record, g.mbarrier? waitId = some record ∧ record.hasAcquire = true := by
  obtain ⟨_,record,_,_,_,hr,ha⟩ := h
  exact ⟨record,hr,ha⟩

theorem tma_descriptor_group_wait_not_mbarrier_completion (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (read waitId : Nat)
    (hnone : g.mbarrier? waitId = none) :
    ¬ g.tmaDescriptorAcquiringCompletion matching read waitId := by
  intro h
  obtain ⟨record,hr,_⟩ := g.tma_descriptor_completion_requires_acquire matching read waitId h
  rw [hnone] at hr
  cases hr

theorem tmaDescriptorCompletionCause_mono (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) {base larger : Rel Nat}
    (hbase : Rel.Subset base larger) {byte : PhysicalByte} {read destination : Nat}
    (h : g.tmaDescriptorCompletionCause matching base byte read destination) :
    g.tmaDescriptorCompletionCause matching larger byte read destination := by
  obtain ⟨waitId,ar,ad,hc,hr,hd,hproxy,hleg⟩ := h
  exact ⟨waitId,ar,ad,hc,hr,hd,hproxy,g.genericProxyLeg_mono hbase hleg⟩

theorem tma_descriptor_completion_needs_generic_destination (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (base : Rel Nat) (byte : PhysicalByte)
    (read destination : Nat)
    (h : g.tmaDescriptorCompletionCause matching base byte read destination) :
    g.memoryProxy destination .generic := by
  obtain ⟨_,_,_,_,_,_,hproxy,_⟩ := h
  exact hproxy

theorem tma_descriptor_completion_does_not_refresh (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (base : Rel Nat) (byte : PhysicalByte)
    (read destination : Nat) (hp : g.memoryProxy destination .tensormap) :
    ¬ g.tmaDescriptorCompletionCause matching base byte read destination := by
  intro h
  have hg := g.tma_descriptor_completion_needs_generic_destination
    matching base byte read destination h
  obtain ⟨m,hm,hgeneric⟩ := hg
  obtain ⟨n,hn,htensor⟩ := hp
  have he : m = n := Option.some.inj (hm.symm.trans hn)
  subst n
  rw [hgeneric] at htensor
  cases htensor


/-- The actual TMA event builder supplies both identities and the descriptor
read required by the completion relation. Layout/rf/co are left arbitrary:
this proves provenance, not consistency or completion of the candidate. -/
theorem tma2DEvents_descriptor_pair
    (g : ExecutionGraph SymbolicByte) (issuer : ThreadId) (instruction : Nat)
    (barrier : ByteAddress) (map : TensorMap2D)
    (access : MemoryAccess SymbolicByte) (effects : List (Event SymbolicByte))
    (hevents : g.events = tma2DEvents issuer instruction barrier map
      ⟨.asynchronous issuer instruction 1 0,
        .memory ⟨.gpuThread issuer,.load,⟨.weak,none,.tensormap⟩,some access,none⟩⟩ effects) :
    g.tmaDescriptorReadOf 0 2 := by
  let p : ProgramPoint := ⟨issuer,instruction,0,0⟩
  let d : AsyncIssueRecord := ⟨⟨issuer,instruction,0⟩,.mbarrier barrier map.transferBytes⟩
  let q : ProgramPoint := ⟨issuer,instruction,1,0⟩
  let t : AsyncIssueRecord := ⟨⟨issuer,instruction,1⟩,.group .bulkCopy⟩
  let m : MemoryOperation SymbolicByte :=
    ⟨.gpuThread issuer,.load,⟨.weak,none,.tensormap⟩,some access,none⟩
  have hi : g.asyncIssue? 0 = some (p,d) := by
    simp [asyncIssue?,event?,hevents,tma2DEvents,p,d]
  have ht : g.asyncIssue? 1 = some (q,t) := by
    simp [asyncIssue?,event?,hevents,tma2DEvents,q,t]
  have hr : g.event? 2 = some ⟨.asynchronous issuer instruction 1 0,.memory m⟩ := by
    simp [event?,hevents,tma2DEvents,m]
  refine ⟨p,d,barrier,map.transferBytes,1,q,t,m,hi,rfl,rfl,ht,rfl,rfl,?_,?_,
    rfl,rfl,rfl,rfl⟩
  · exact ⟨q,t,⟨.asynchronous issuer instruction 1 0,.memory m⟩,ht,hr,rfl⟩
  · simp [memory?,hr,Event.memory?]

theorem tma_descriptor_failed_wait_cannot_publish (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (read waitId : Nat)
    (record : MBarrierRecord) (wait : MBarrierWaitRecord)
    (hr : g.mbarrier? waitId = some record)
    (hop : record.operation = .wait wait) (hfailed : wait.success = false) :
    ¬ g.tmaDescriptorAcquiringCompletion matching read waitId := by
  intro h
  obtain ⟨record',wait',hr',hop',hs⟩ :=
    g.tma_descriptor_completion_wait_success matching read waitId h
  have he : record' = record := Option.some.inj (hr'.symm.trans hr)
  subst record'
  have hw : wait' = wait := MBarrierOperation.wait.inj (hop'.symm.trans hop)
  subst wait'
  rw [hfailed] at hs
  cases hs

end ExecutionGraph
end PTX.Model
