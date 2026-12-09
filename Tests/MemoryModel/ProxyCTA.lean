import Common.PTX.Observation.Completion

namespace PTX.Tests.ProxyCTA
open PTX.Model

def ctaA : CTAId := ⟨⟨0,0,0⟩,0⟩
def ctaB : CTAId := ⟨⟨0,0,0⟩,1⟩
def producer : ThreadId := ⟨ctaA,0,⟨0,by decide⟩⟩
def consumer : ThreadId := ⟨ctaB,0,⟨0,by decide⟩⟩
def point (thread : ThreadId) (instruction : Nat) : ProgramPoint := ⟨thread,instruction,0,0⟩
def flagAccess : MemoryAccess (BitVec 8) :=
  ⟨⟨.global 0,1024,4,by decide,by decide⟩,fun _ => 1⟩
def sourceAccess : MemoryAccess (BitVec 8) :=
  ⟨⟨.global 0,0,16,by decide,by decide⟩,fun _ => 7⟩
def flagStore : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread producer,.store,⟨.release,some .gpu,.generic⟩,none,some flagAccess⟩
def flagLoad : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread consumer,.load,⟨.acquire,some .gpu,.generic⟩,some flagAccess,none⟩
def copyRead : MemoryOperation (BitVec 8) :=
  ⟨.gpuThread consumer,.load,⟨.weak,none,.async⟩,some sourceAccess,none⟩
def issue : AsyncIssueRecord :=
  ⟨⟨consumer,1,0⟩,.mbarrier ⟨.shared ctaB,0⟩ 16⟩
def fenceEvent : Event (BitVec 8) :=
  ⟨.program (point producer 0),.proxyFence (asyncProxyFence .global producer)⟩
def storeEvent : Event (BitVec 8) := ⟨.program (point producer 1),.memory flagStore⟩
def loadEvent : Event (BitVec 8) := ⟨.program (point consumer 0),.memory flagLoad⟩
def readEvent : Event (BitVec 8) := ⟨.asynchronous consumer 1 0 0,.memory copyRead⟩
def graph : ExecutionGraph (BitVec 8) :=
  { events := [fenceEvent,storeEvent,loadEvent,
      ⟨.program (point consumer 1),.asyncIssue issue⟩,readEvent]
    layout := fun address => match address.space with
      | .global 0 => some ⟨0,address.offset.toNat⟩
      | .shared _ => some ⟨1,address.offset.toNat⟩
      | _ => none
    initial := fun _ => 0
    rf := fun byte source read => byte = ⟨0,1024⟩ ∧ source = .event 1 ∧ read = 2
    co := fun _ _ _ => False
    sc := fun _ _ => False }

theorem flag_operations_are_morally_strong :
    flagStore.morallyStrong graph.po 1 2 flagLoad := by
  refine ⟨Or.inr (Or.inr ⟨.gpu,.gpu,rfl,rfl,rfl,rfl⟩),rfl,?_⟩
  intro a b ha hb
  simp [flagStore,flagLoad] at ha hb
  subst a
  subst b
  exact ⟨rfl,rfl,rfl⟩

theorem actual_flag_relay_synchronizes :
    graph.acquireReleaseSW 1 2 := by
  have hw : graph.strongWrite 1 :=
    ⟨storeEvent,rfl,flagStore,flagAccess,.gpu,rfl,rfl,rfl⟩
  have hr : graph.strongRead 2 :=
    ⟨loadEvent,rfl,flagLoad,flagAccess,.gpu,rfl,rfl,by decide,rfl⟩
  have hob : graph.toByteGraph.Observation graph.po 1 2 :=
    .direct ⟨flagStore,flagLoad,rfl,rfl,flag_operations_are_morally_strong⟩
      ⟨⟨0,1024⟩,rfl,rfl,rfl⟩
  exact ⟨1,2,Or.inl ⟨rfl,hw,storeEvent,rfl,rfl⟩,
    Or.inl ⟨rfl,hr,loadEvent,rfl,rfl⟩,hob,
    storeEvent,loadEvent,rfl,rfl,flag_operations_are_morally_strong⟩

theorem producer_fence_precedes_consumer_copy_in_base
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    graph.copyAwareBaseCausality barriers mbarriers 0 4 := by
  have h01 : graph.copyAwareBaseCausality barriers mbarriers 0 1 :=
    graph.po_into_copy_aware_base barriers mbarriers
      ⟨point producer 0,point producer 1,rfl,rfl,rfl,by decide⟩
  have h12 : graph.copyAwareBaseCausality barriers mbarriers 1 2 :=
    Rel.TC.edge (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl actual_flag_relay_synchronizes)))))
  have h23 : graph.copyAwareBaseCausality barriers mbarriers 2 3 :=
    graph.po_into_copy_aware_base barriers mbarriers
      ⟨point consumer 0,point consumer 1,rfl,rfl,rfl,by decide⟩
  have hi : graph.asyncIssueOrder 3 4 :=
    ⟨⟨point consumer 1,issue,readEvent,rfl,rfl,rfl⟩,rfl,
      point consumer 1,issue,rfl,by decide⟩
  have h34 : graph.copyAwareBaseCausality barriers mbarriers 3 4 :=
    Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
  exact Rel.tc_trans h01 (Rel.tc_trans h12 (Rel.tc_trans h23 h34))

theorem producer_global_fence_covers_the_consumer_byte :
    graph.fenceCoversMemoryByte (asyncProxyFence .global producer) 4 ⟨0,0⟩ := by
  exact ⟨⟨.global 0,0⟩,
    ⟨rfl,copyRead,sourceAccess,rfl,Or.inl rfl,rfl,by decide,by decide⟩,
    rfl,True.intro⟩

/-- Even actual inter-CTA release/acquire BC and byte coverage cannot turn
the producer's local async fence into the consumer CTA's proxy fence. -/
theorem producer_async_fence_cannot_refresh_consumer_async_proxy
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    ¬ graph.destinationProxyBridge
      (graph.copyAwareBaseCausality barriers mbarriers) ⟨0,0⟩ 0 4 .async := by
  intro h
  have hc := graph.destination_proxy_bridge_same_cta
    (graph.copyAwareBaseCausality barriers mbarriers) ⟨0,0⟩ 0 4 .async h
  simp [ExecutionGraph.sameCTA,ExecutionGraph.event?,graph,fenceEvent,readEvent,
    EventOrigin.participant,point,producer,consumer,ctaA,ctaB] at hc

/- An event-path regression, not a complete bulk-copy kernel witness. -/
end PTX.Tests.ProxyCTA
