import Common.PTX.MemoryModel.Relations.WgmmaOrdering
import Common.PTX.Observation.Observation

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

/-- API-synchronized kernel completion covers asynchronous agents as well as
thread exits. The event-list position supplies none of this ordering. -/
theorem asynchronous_completion_sw (g : ExecutionGraph Byte)
    (effect finish : Nat) (event boundary : Event Byte)
    (thread : ThreadId) (instruction agent slot : Nat) (launch : LaunchId)
    (he : g.event? effect = some event)
    (ho : event.origin = .asynchronous thread instruction agent slot)
    (hf : g.event? finish = some boundary)
    (hb : boundary.origin = .boundary launch)
    (hk : boundary.kind = .boundary .kernelEnd)
    (hl : thread.launch = launch) : g.completionSW effect finish := by
  exact Or.inr (Or.inr (Or.inr
    ⟨event,boundary,thread,instruction,agent,slot,launch,he,hf,ho,hb,hk,hl⟩))

theorem boundary_observer_completion_sw (g : ExecutionGraph Byte)
    (finish read : Nat) (boundary observer : Event Byte)
    (launch : LaunchId) (address : ByteAddress)
    (hf : g.event? finish = some boundary)
    (hb : boundary.origin = .boundary launch)
    (hk : boundary.kind = .boundary .kernelEnd)
    (hr : g.event? read = some observer)
    (ho : observer.origin = .observer launch address)
    (hm : (∃ memory, observer.memory? = some memory)) :
    g.completionSW finish read :=
  Or.inr (Or.inl ⟨boundary,observer,launch,address,hf,hr,hb,hk,ho,hm⟩)

/-- Final-byte visibility of an async write comes from API synchronization
and the ordinary memory laws, never from a selected expected output value. -/
theorem asynchronous_cause_to_observer (g : ExecutionGraph Byte)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (byte : PhysicalByte) (effect finish read : Nat)
    (ae ar : ByteAddress) (proxy : Proxy)
    (he : g.accessesAddress effect ae byte)
    (hr : g.accessesAddress read ar byte)
    (hpe : g.memoryProxy effect proxy) (hpr : g.memoryProxy read .generic)
    (hcomplete : g.completionSW effect finish)
    (hobserve : g.completionSW finish read) :
    g.wgmmaAwareCause barriers mbarriers byte effect read := by
  have hafter : g.ordinaryBaseCausality barriers finish read :=
    g.sw_into_ordinary_base barriers (Or.inr (Or.inr (Or.inr hobserve)))
  have hpp : g.completionProxyPreservedBase
      (g.ordinaryBaseCausality barriers) byte effect read :=
    ⟨ae,ar,proxy,.generic,effect,finish,he,hr,hpe,hpr,by decide,
      Or.inl rfl,hcomplete,Or.inr hafter⟩
  have hordinary : g.ordinaryCause barriers byte effect read := Or.inl (Or.inr hpp)
  exact g.copy_aware_cause_subset_wgmma_cause barriers mbarriers byte
    (g.ordinary_cause_subset_copy_aware_cause barriers mbarriers byte hordinary)

theorem memoryProxy_unique (g : ExecutionGraph Byte) (id : Nat) (p q : Proxy)
    (hp : g.memoryProxy id p) (hq : g.memoryProxy id q) : p = q := by
  obtain ⟨m,hm,hmp⟩ := hp
  obtain ⟨n,hn,hnq⟩ := hq
  have hmn : m = n := Option.some.inj (hm.symm.trans hn)
  subst n
  exact hmp.symm.trans hnq

/-- API synchronization does not by itself refresh a tensormap-proxy read.
This exception must survive multi-kernel composition. -/
theorem completion_proxy_does_not_refresh_tensormap (g : ExecutionGraph Byte)
    (base : Rel Nat) (byte : PhysicalByte) (x read : Nat)
    (hmap : g.memoryProxy read .tensormap) :
    ¬ g.completionProxyPreservedBase base byte x read := by
  rintro ⟨_,_,_,py,_,_,_,_,_,hpy,hnot,_⟩
  exact hnot (g.memoryProxy_unique read py .tensormap hpy hmap)

end ExecutionGraph
end PTX.Model
