import Common.PTX.MemoryModel.Relations.CopyAwareCausality
import Common.PTX.MemoryModel.Protocols.WgmmaProtocolCore

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

/-- Actual shared-load effects of this WGMMA instruction. Metadata, issued
async identity and data operation must all belong to the same execution. -/
def wgmmaReadOf (g : ExecutionGraph Byte) (operation read : Nat) : Prop :=
  ∃ issue memory,
    g.wgmmaAsyncIssueOf operation issue ∧ g.asyncEffectOf issue read ∧
    g.memory? read = some memory ∧ memory.kind = .load ∧
    memory.attributes = ⟨.weak, none, .async⟩

/-- WGMMA has no automatic issue-to-data order. An actual async proxy fence
orders the covered shared reads requested by the later WGMMA. The fence's
state-space qualification is checked on every byte of that input access. -/
def wgmmaProxyFenceOrder (g : ExecutionGraph Byte) (f read : Nat) : Prop :=
  ∃ operation event fence memory access,
    g.wgmmaReadOf operation read ∧
    g.event? f = some event ∧ event.kind = .proxyFence fence ∧
    fence.mode = .bidirectional ∧ fence.permits .generic .async ∧
    g.po f operation ∧ g.memory? read = some memory ∧ memory.read = some access ∧
    ∀ i, fence.coversAddress (access.footprint.byteAt i)

/-- Completion/ordinary-copy edges are retained; no implicit complete-tx
control edge is put into this transitive closure. -/
def wgmmaAwareBaseCausality (g : ExecutionGraph Byte) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) : Rel Nat :=
  Rel.TC (Rel.union (g.copyAwareBaseCausality barriers mbarriers) g.wgmmaProxyFenceOrder)

theorem copy_aware_base_subset_wgmma_base (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    Rel.Subset (g.copyAwareBaseCausality barriers mbarriers)
      (g.wgmmaAwareBaseCausality barriers mbarriers) := by
  intro x y h
  exact Rel.TC.edge (Or.inl h)

theorem po_into_wgmma_base (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    {x y : Nat} (h : g.po x y) :
    g.wgmmaAwareBaseCausality barriers mbarriers x y :=
  g.copy_aware_base_subset_wgmma_base barriers mbarriers
    (g.po_into_copy_aware_base barriers mbarriers h)

theorem wgmma_proxy_fence_into_base (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    {x y : Nat} (h : g.wgmmaProxyFenceOrder x y) :
    g.wgmmaAwareBaseCausality barriers mbarriers x y :=
  Rel.TC.edge (Or.inr h)

/-- An acquiring completion publishes bulk data to generic accesses. A
same-CTA async input may use that completion directly; another CTA requires
an actual generic-to-async fence at the reading CTA after the observing wait.
The implicit completion prefix remains nontransitive and is not a BC edge. -/
def bulkToWgmmaCause (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (base : Rel Nat) (b : PhysicalByte) (effect read : Nat) : Prop :=
  ∃ waitId operation ax ay,
    g.bulkAcquiringCompletion matching effect waitId ∧
    g.wgmmaReadOf operation read ∧
    g.accessesAddress effect ax b ∧ g.accessesAddress read ay b ∧
    g.memoryProxy effect .async ∧
    ((g.sameCTA effect read ∧ g.genericProxyLeg base waitId operation ax ay) ∨
      ∃ fence, g.genericProxyLeg base waitId fence ax ay ∧
        g.destinationProxyBridge base b fence read .async)

/-- cp.async.mbarrier.arrive publishes generic-proxy copy data. A later
WGMMA input additionally needs an actual generic-to-async fence. This is an
explicit compound path, not transitive closure of the causality relation. -/
def copyMBarrierToWgmmaCause (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    (base : Rel Nat) (b : PhysicalByte) (effect read : Nat) : Prop :=
  ∃ waitId operation fence ax ay,
    g.copyMBarrierAcquiringCompletion matching effect waitId ∧
    g.wgmmaReadOf operation read ∧
    g.accessesAddress effect ax b ∧ g.accessesAddress read ay b ∧
    g.memoryProxy effect .generic ∧
    g.genericProxyLeg base waitId fence ax ay ∧
    g.destinationProxyBridge base b fence read .async

/-- The WGMMA group's observed completion supplies the implicit async-generic
proxy fence for subsequent generic accesses, including buffer overwrite. -/
def wgmmaGroupCompletionCause (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (read destination : Nat) : Prop :=
  ∃ operation waitId point wait ax ay,
    g.wgmmaReadOf operation read ∧
    g.asyncWait? waitId = some (point, wait) ∧
    wait.family = .wgmma ∧ wait.completion = .full ∧
    g.groupCompletionOrder read waitId ∧
    g.accessesAddress read ax b ∧ g.accessesAddress destination ay b ∧
    g.memoryProxy destination .generic ∧
    g.genericProxyLeg base waitId destination ax ay

/-- The original complete proxy/completion expression,parameterized by
its computed base and synchronization relations. Single and stream contexts reuse this one body. -/
def wgmmaProxyPreservedForBaseAndSync (g : ExecutionGraph Byte)
    (mbarriers : MBarrierMatching) (base synchronization : Rel Nat) (b : PhysicalByte) (x y : Nat) : Prop :=
  (g.explicitProxyPreservedBase base b x y ∨
    g.synchronizationProxyPreservedBase base synchronization b x y) ∨
  g.bulkCompletionCause mbarriers base b x y ∨
  g.bulkGroupCompletionCause base b x y ∨
  g.copyMBarrierCause mbarriers base b x y ∨
  g.bulkToWgmmaCause mbarriers base b x y ∨
  g.copyMBarrierToWgmmaCause mbarriers base b x y ∨
  g.wgmmaGroupCompletionCause base b x y ∨
  g.tmaDescriptorCompletionCause mbarriers base b x y

def wgmmaCauseForBaseAndSync (g : ExecutionGraph Byte)
    (mbarriers : MBarrierMatching) (base synchronization : Rel Nat) (b : PhysicalByte) (x y : Nat) : Prop :=
  g.wgmmaProxyPreservedForBaseAndSync mbarriers base synchronization b x y ∨
  ∃ z,g.toByteGraph.Observation g.po x z ∧ g.wgmmaProxyPreservedForBaseAndSync mbarriers base synchronization b z y

/-- Original standalone synchronization is the default specialization. -/
def wgmmaProxyPreservedForBase (g : ExecutionGraph Byte)
    (mbarriers : MBarrierMatching) (base : Rel Nat) (b : PhysicalByte) (x y : Nat) : Prop :=
  g.wgmmaProxyPreservedForBaseAndSync mbarriers base g.completionSW b x y

def wgmmaCauseForBase (g : ExecutionGraph Byte)
    (mbarriers : MBarrierMatching) (base : Rel Nat) (b : PhysicalByte) (x y : Nat) : Prop :=
  g.wgmmaCauseForBaseAndSync mbarriers base g.completionSW b x y

def wgmmaAwareProxyPreserved (g : ExecutionGraph Byte) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) (b : PhysicalByte) (x y : Nat) : Prop :=
  g.wgmmaProxyPreservedForBase mbarriers (g.wgmmaAwareBaseCausality barriers mbarriers) b x y

def wgmmaAwareCause (g : ExecutionGraph Byte) (barriers : BarrierMatching)
    (mbarriers : MBarrierMatching) (b : PhysicalByte) (x y : Nat) : Prop :=
  g.wgmmaCauseForBase mbarriers (g.wgmmaAwareBaseCausality barriers mbarriers) b x y

theorem bulk_to_wgmma_requires_actual_acquiring_completion (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (base : Rel Nat) (b : PhysicalByte) (effect read : Nat)
    (h : g.bulkToWgmmaCause matching base b effect read) :
    ∃ waitId operation, g.bulkAcquiringCompletion matching effect waitId ∧
      g.wgmmaReadOf operation read := by
  obtain ⟨waitId, operation, _, _, hc, hr, _⟩ := h
  exact ⟨waitId, operation, hc, hr⟩

theorem bulk_to_wgmma_into_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (b : PhysicalByte) (effect read : Nat)
    (h : g.bulkToWgmmaCause mbarriers
      (g.wgmmaAwareBaseCausality barriers mbarriers) b effect read) :
    g.wgmmaAwareCause barriers mbarriers b effect read :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))

theorem wgmma_completion_into_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (b : PhysicalByte) (read destination : Nat)
    (h : g.wgmmaGroupCompletionCause
      (g.wgmmaAwareBaseCausality barriers mbarriers) b read destination) :
    g.wgmmaAwareCause barriers mbarriers b read destination :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))))
theorem tma_descriptor_into_wgmma_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (read destination : Nat)
    (h : g.tmaDescriptorCompletionCause mbarriers
      (g.wgmmaAwareBaseCausality barriers mbarriers) byte read destination) :
    g.wgmmaAwareCause barriers mbarriers byte read destination :=
  Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))))

theorem copyMBarrierCause_mono (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    {base larger : Rel Nat} (hbase : Rel.Subset base larger)
    {b : PhysicalByte} {x y : Nat} (h : g.copyMBarrierCause matching base b x y) :
    g.copyMBarrierCause matching larger b x y := by
  obtain ⟨waitId, ax, ay, hc, hx, hy, hpx, hpy, hleg⟩ := h
  exact ⟨waitId, ax, ay, hc, hx, hy, hpx, hpy, g.genericProxyLeg_mono hbase hleg⟩

theorem copy_aware_proxy_subset_wgmma_proxy (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (b : PhysicalByte) (x y : Nat)
    (h : g.copyAwareProxyPreserved barriers mbarriers b x y) :
    g.wgmmaAwareProxyPreserved barriers mbarriers b x y := by
  have hbase := g.copy_aware_base_subset_wgmma_base barriers mbarriers
  rcases h with hp | hb | hg | hc | ht
  · exact Or.inl (g.proxyPreservedBaseFor_mono hbase hp)
  · exact Or.inr (Or.inl (g.bulkCompletionCause_mono mbarriers hbase hb))
  · exact Or.inr (Or.inr (Or.inl (g.bulkGroupCompletionCause_mono hbase hg)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (g.copyMBarrierCause_mono mbarriers hbase hc))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (g.tmaDescriptorCompletionCause_mono mbarriers hbase ht)))))))

theorem copy_aware_cause_subset_wgmma_cause (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) (b : PhysicalByte) :
    Rel.Subset (g.copyAwareCause barriers mbarriers b) (g.wgmmaAwareCause barriers mbarriers b) := by
  intro x y h
  rcases h with hp | ⟨z, ho, hp⟩
  · exact Or.inl (g.copy_aware_proxy_subset_wgmma_proxy barriers mbarriers b x y hp)
  · exact Or.inr ⟨z, ho, g.copy_aware_proxy_subset_wgmma_proxy barriers mbarriers b z y hp⟩


/-- Register-control instructions cannot act as an async memory proxy fence. -/
theorem wgmma_control_is_not_memory_proxy_fence (g : ExecutionGraph Byte)
    (f read : Nat) (point : ProgramPoint) (record : WgmmaControlRecord)
    (hcontrol : g.wgmmaControl? f = some (point, record)) :
    ¬ g.wgmmaProxyFenceOrder f read := by
  rintro ⟨_, event, fence, _, _, _, he, hk, _⟩
  unfold wgmmaControl? at hcontrol
  simp only [he] at hcontrol
  cases event.origin <;> simp_all

theorem generic_write_to_wgmma_from_proxy_fence (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (b : PhysicalByte) (write fence read : Nat) (aw ar : ByteAddress)
    (hw : g.accessesAddress write aw b) (hr : g.accessesAddress read ar b)
    (hpw : g.memoryProxy write .generic) (hpr : g.memoryProxy read .async)
    (hbridge : g.destinationProxyBridge
      (g.wgmmaAwareBaseCausality barriers mbarriers) b fence read .async)
    (hleg : g.genericProxyLeg
      (g.wgmmaAwareBaseCausality barriers mbarriers) write fence aw ar) :
    g.wgmmaAwareCause barriers mbarriers b write read := by
  exact Or.inl (Or.inl (Or.inl (Or.inl ⟨aw, ar, .generic, .async, hw, hr, hpw, hpr,
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, fence, hbridge, hleg⟩)))⟩)))

theorem relaxed_wait_cannot_supply_wgmma_bulk_completion (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (effect waitId read operation : Nat)
    (record : MBarrierRecord)
    (hrecord : g.mbarrier? waitId = some record) (hrelaxed : record.semantics = .relaxed) :
    ¬ (g.bulkAcquiringCompletion matching effect waitId ∧
      g.wgmmaReadOf operation read) := by
  rintro ⟨hc, _⟩
  exact g.relaxed_wait_does_not_publish_bulk matching effect waitId record hrecord hrelaxed hc


theorem bulk_to_wgmma_cross_cta_needs_proxy_fence (g : ExecutionGraph Byte)
    (matching : MBarrierMatching) (base : Rel Nat) (b : PhysicalByte)
    (effect read : Nat) (h : g.bulkToWgmmaCause matching base b effect read)
    (hne : ¬ g.sameCTA effect read) :
    ∃ waitId operation fence ax ay,
      g.bulkAcquiringCompletion matching effect waitId ∧
      g.wgmmaReadOf operation read ∧
      g.genericProxyLeg base waitId fence ax ay ∧
      g.destinationProxyBridge base b fence read .async := by
  obtain ⟨waitId,operation,ax,ay,hc,hr,_,_,_,hpath⟩ := h
  rcases hpath with ⟨hcta,_⟩ | ⟨fence,hleg,hbridge⟩
  · exact False.elim (hne hcta)
  · exact ⟨waitId,operation,fence,ax,ay,hc,hr,hleg,hbridge⟩

theorem bulkToWgmmaCause_mono (g : ExecutionGraph Byte) (matching : MBarrierMatching)
    {base larger : Rel Nat} (hbase : Rel.Subset base larger)
    {b : PhysicalByte} {effect read : Nat}
    (h : g.bulkToWgmmaCause matching base b effect read) :
    g.bulkToWgmmaCause matching larger b effect read := by
  obtain ⟨waitId,operation,ax,ay,hc,hr,hx,hy,hp,hpath⟩ := h
  refine ⟨waitId,operation,ax,ay,hc,hr,hx,hy,hp,?_⟩
  rcases hpath with ⟨hcta,hleg⟩ | ⟨fence,hleg,hbridge⟩
  · exact Or.inl ⟨hcta,g.genericProxyLeg_mono hbase hleg⟩
  · exact Or.inr ⟨fence,g.genericProxyLeg_mono hbase hleg,
      g.destinationProxyBridge_mono hbase hbridge⟩

end ExecutionGraph
end PTX.Model
