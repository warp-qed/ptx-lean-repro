import Common.PTX.Ordering

namespace PTX.Model
universe u
namespace ExecutionGraph
variable {Byte : Type u}

/-- Exact virtual byte used by an operation, together with its resolved physical
byte. Virtual alias identity is preserved separately from physical overlap. -/
def accessesAddress (g : ExecutionGraph Byte) (id : Nat)
    (a : ByteAddress) (b : PhysicalByte) : Prop :=
  g.layout a = some b ∧ ∃ m access,
    g.memory? id = some m ∧ (m.read = some access ∨ m.write = some access) ∧
    access.footprint.contains a

def memoryProxy (g : ExecutionGraph Byte) (id : Nat) (p : Proxy) : Prop :=
  ∃ m, g.memory? id = some m ∧ m.attributes.proxy = p

def sameCTA (g : ExecutionGraph Byte) (x y : Nat) : Prop :=
  ∃ e f t u, g.event? x = some e ∧ g.event? y = some f ∧
    e.origin.participant = .gpuThread t ∧
    f.origin.participant = .gpuThread u ∧ t.cta = u.cta

/-- Coverage is checked on the endpoint's actual virtual address; a shared
qualifier cannot acquire a global byte through an unrelated layout alias. -/
def fenceCoversMemoryByte (g : ExecutionGraph Byte) (fence : ProxyFence)
    (id : Nat) (b : PhysicalByte) : Prop :=
  ∃ address, g.accessesAddress id address b ∧ fence.coversAddress address

/-- A bidirectional-fence switch from the source's proxy to generic. Fence direction,
CTA, byte coverage and location on the base-causality path all matter. -/
def sourceProxyBridge (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (x f : Nat) (proxy : Proxy) : Prop :=
  ∃ e fence source, g.event? f = some e ∧ e.kind = .proxyFence fence ∧
    g.event? x = some source ∧
    fence.mode = .bidirectional ∧ fence.permits proxy .generic ∧
    g.sameCTA x f ∧
    g.fenceCoversMemoryByte fence x b ∧ base x f

/-- A bidirectional-fence switch from generic to the destination's proxy. -/
def destinationProxyBridge (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (f y : Nat) (proxy : Proxy) : Prop :=
  ∃ e fence destination, g.event? f = some e ∧ e.kind = .proxyFence fence ∧
    g.event? y = some destination ∧
    fence.mode = .bidirectional ∧ fence.permits .generic proxy ∧
    g.sameCTA f y ∧
    g.fenceCoversMemoryByte fence y b ∧ base f y

/-- The generic portion of the path, with a required alias fence when virtual
addresses differ. It is not enough that the addresses resolve to the same byte. -/
def genericProxyLeg (g : ExecutionGraph Byte) (base : Rel Nat)
    (x y : Nat) (a b : ByteAddress) : Prop :=
  (a = b ∧ base x y) ∨
  (∃ f event, g.event? f = some event ∧ event.kind = .aliasFence ∧
    base x f ∧ base f y)

/-- §8.9.5 proxy preservation for bidirectional, byte-covered fences. The three
generic-leg cases each allow an optional alias-fence path; together with the
two direct cases they correspond to the eight paths in the mixed-proxy model.
Protocol-supplied implicit proxy bridges are added by the async layer. -/
def explicitProxyPreservedBase (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (x y : Nat) : Prop :=
  ∃ ax ay px py, g.accessesAddress x ax b ∧ g.accessesAddress y ay b ∧
    g.memoryProxy x px ∧ g.memoryProxy y py ∧
    ((ax = ay ∧ px = .generic ∧ py = .generic ∧ base x y) ∨
     (ax = ay ∧ px = py ∧ g.sameCTA x y ∧ base x y) ∨
     (py = .generic ∧ ∃ f, g.sourceProxyBridge base b x f px ∧
       g.genericProxyLeg base f y ax ay) ∨
     (px = .generic ∧ ∃ f, g.destinationProxyBridge base b f y py ∧
       g.genericProxyLeg base x f ax ay) ∨
     (∃ f h, g.sourceProxyBridge base b x f px ∧
       g.destinationProxyBridge base b h y py ∧
       g.genericProxyLeg base f h ax ay))

/-- API synchronization also preserves proxy visibility, with the paper's
tensormap exception. Both endpoints must access this same physical byte. -/
def completionProxyPreservedBase (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (x y : Nat) : Prop :=
  ∃ ax ay px py a c, g.accessesAddress x ax b ∧ g.accessesAddress y ay b ∧
    g.memoryProxy x px ∧ g.memoryProxy y py ∧ py ≠ .tensormap ∧
    Rel.optional base x a ∧ g.completionSW a c ∧ Rel.optional base c y

/-- Reusable proxy/observation construction for an explicitly computed base.
The final model must supply the full base relation; this function alone is
not a consistency or synchronization definition. -/
def proxyPreservedBaseFor (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) : Rel Nat :=
  Rel.union (g.explicitProxyPreservedBase base b)
    (g.completionProxyPreservedBase base b)

def causeForBase (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (x y : Nat) : Prop :=
  g.proxyPreservedBaseFor base b x y ∨
    ∃ z, g.toByteGraph.Observation g.po x z ∧ g.proxyPreservedBaseFor base b z y

theorem generic_cause_for_base (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (x y : Nat) (a : ByteAddress)
    (hx : g.accessesAddress x a b) (hy : g.accessesAddress y a b)
    (hpx : g.memoryProxy x .generic) (hpy : g.memoryProxy y .generic)
    (hbase : base x y) : g.causeForBase base b x y := by
  exact Or.inl (Or.inl ⟨a, a, .generic, .generic, hx, hy, hpx, hpy,
    Or.inl ⟨rfl, rfl, rfl, hbase⟩⟩)

def ordinaryProxyPreservedBase (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (b : PhysicalByte) : Rel Nat :=
  Rel.union
    (g.explicitProxyPreservedBase (g.ordinaryBaseCausality matching) b)
    (g.completionProxyPreservedBase (g.ordinaryBaseCausality matching) b)

/-- Causality is not assumed transitive. Observation may prefix a
proxy-preserved base-causality edge exactly as specified in §8.9.5. -/
def ordinaryCause (g : ExecutionGraph Byte) (matching : BarrierMatching)
    (b : PhysicalByte) (x y : Nat) : Prop :=
  g.ordinaryProxyPreservedBase matching b x y ∨
    ∃ z, g.toByteGraph.Observation g.po x z ∧
      g.ordinaryProxyPreservedBase matching b z y

theorem generic_cause_from_base (g : ExecutionGraph Byte)
    (matching : BarrierMatching) (b : PhysicalByte) (x y : Nat) (a : ByteAddress)
    (hx : g.accessesAddress x a b) (hy : g.accessesAddress y a b)
    (hpx : g.memoryProxy x .generic) (hpy : g.memoryProxy y .generic)
    (hbase : g.ordinaryBaseCausality matching x y) :
    g.ordinaryCause matching b x y := by
  exact Or.inl (Or.inl ⟨a, a, .generic, .generic, hx, hy, hpx, hpy,
    Or.inl ⟨rfl, rfl, rfl, hbase⟩⟩)

theorem generic_cause_from_barrier_chain (g : ExecutionGraph Byte)
    (matching : BarrierMatching) (b : PhysicalByte) (w arr ret r : Nat)
    (address : ByteAddress)
    (hw : g.accessesAddress w address b) (hr : g.accessesAddress r address b)
    (hpw : g.memoryProxy w .generic) (hpr : g.memoryProxy r .generic)
    (hbefore : g.po w arr) (hbar : g.barrierSW matching arr ret)
    (hafter : g.po ret r) :
    g.ordinaryCause matching b w r := by
  apply generic_cause_from_base g matching b w r address hw hr hpw hpr
  apply Rel.tc_trans (g.po_into_ordinary_base matching hbefore)
  apply Rel.tc_trans
    (g.sw_into_ordinary_base matching (Or.inr (Or.inl hbar)))
  exact g.po_into_ordinary_base matching hafter


theorem completion_cause_from_exit (g : ExecutionGraph Byte)
    (matching : BarrierMatching) (b : PhysicalByte) (w exit finish r : Nat)
    (aw ar : ByteAddress) (pw pr : Proxy)
    (hw : g.accessesAddress w aw b) (hr : g.accessesAddress r ar b)
    (hpw : g.memoryProxy w pw) (hpr : g.memoryProxy r pr)
    (hproxy : pr ≠ .tensormap)
    (hbefore : g.po w exit) (hexit : g.completionSW exit finish)
    (hobserve : g.completionSW finish r) :
    g.ordinaryCause matching b w r := by
  exact Or.inl (Or.inr ⟨aw, ar, pw, pr, exit, finish, hw, hr, hpw, hpr,
    hproxy, Or.inr (g.po_into_ordinary_base matching hbefore), hexit,
    Or.inr (g.sw_into_ordinary_base matching
      (Or.inr (Or.inr (Or.inr hobserve))))⟩)

#print axioms completion_cause_from_exit

#print axioms generic_cause_from_barrier_chain

theorem sourceProxyBridge_mono (g : ExecutionGraph Byte) {base larger : Rel Nat}
    (hbase : Rel.Subset base larger) {b : PhysicalByte} {x f : Nat} {proxy : Proxy}
    (h : g.sourceProxyBridge base b x f proxy) :
    g.sourceProxyBridge larger b x f proxy := by
  obtain ⟨e, fence, source, he, hf, hx, hmode, hs, hcta, hcover, hp⟩ := h
  exact ⟨e, fence, source, he, hf, hx, hmode, hs, hcta, hcover, hbase hp⟩

theorem destinationProxyBridge_mono (g : ExecutionGraph Byte) {base larger : Rel Nat}
    (hbase : Rel.Subset base larger) {b : PhysicalByte} {f y : Nat} {proxy : Proxy}
    (h : g.destinationProxyBridge base b f y proxy) :
    g.destinationProxyBridge larger b f y proxy := by
  obtain ⟨e, fence, destination, he, hf, hy, hmode, hs, hcta, hcover, hp⟩ := h
  exact ⟨e, fence, destination, he, hf, hy, hmode, hs, hcta, hcover, hbase hp⟩

theorem genericProxyLeg_mono (g : ExecutionGraph Byte) {base larger : Rel Nat}
    (hbase : Rel.Subset base larger) {x y : Nat} {a b : ByteAddress}
    (h : g.genericProxyLeg base x y a b) :
    g.genericProxyLeg larger x y a b := by
  rcases h with ⟨heq, hp⟩ | ⟨f, event, he, hk, hbefore, hafter⟩
  · exact Or.inl ⟨heq, hbase hp⟩
  · exact Or.inr ⟨f, event, he, hk, hbase hbefore, hbase hafter⟩

theorem explicitProxyPreservedBase_mono (g : ExecutionGraph Byte)
    {base larger : Rel Nat} (hbase : Rel.Subset base larger)
    {b : PhysicalByte} {x y : Nat}
    (h : g.explicitProxyPreservedBase base b x y) :
    g.explicitProxyPreservedBase larger b x y := by
  obtain ⟨ax, ay, px, py, hx, hy, hpx, hpy, hpath⟩ := h
  refine ⟨ax, ay, px, py, hx, hy, hpx, hpy, ?_⟩
  rcases hpath with h | h | h | h | h
  · exact Or.inl ⟨h.1, h.2.1, h.2.2.1, hbase h.2.2.2⟩
  · exact Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2.1, hbase h.2.2.2⟩)
  · obtain ⟨hp, f, hf, hleg⟩ := h
    exact Or.inr (Or.inr (Or.inl ⟨hp, f,
      g.sourceProxyBridge_mono hbase hf, g.genericProxyLeg_mono hbase hleg⟩))
  · obtain ⟨hp, f, hf, hleg⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hp, f,
      g.destinationProxyBridge_mono hbase hf, g.genericProxyLeg_mono hbase hleg⟩)))
  · obtain ⟨f, endpoint, hf, he, hleg⟩ := h
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨f, endpoint,
      g.sourceProxyBridge_mono hbase hf, g.destinationProxyBridge_mono hbase he,
      g.genericProxyLeg_mono hbase hleg⟩)))

theorem completionProxyPreservedBase_mono (g : ExecutionGraph Byte)
    {base larger : Rel Nat} (hbase : Rel.Subset base larger)
    {b : PhysicalByte} {x y : Nat}
    (h : g.completionProxyPreservedBase base b x y) :
    g.completionProxyPreservedBase larger b x y := by
  obtain ⟨ax, ay, px, py, a, c, hx, hy, hpx, hpy, hn, hbefore, hsync, hafter⟩ := h
  refine ⟨ax, ay, px, py, a, c, hx, hy, hpx, hpy, hn, ?_, hsync, ?_⟩
  · rcases hbefore with heq | hp
    · exact Or.inl heq
    · exact Or.inr (hbase hp)
  · rcases hafter with heq | hp
    · exact Or.inl heq
    · exact Or.inr (hbase hp)

theorem proxyPreservedBaseFor_mono (g : ExecutionGraph Byte)
    {base larger : Rel Nat} (hbase : Rel.Subset base larger)
    {b : PhysicalByte} {x y : Nat}
    (h : g.proxyPreservedBaseFor base b x y) :
    g.proxyPreservedBaseFor larger b x y := by
  rcases h with he | hc
  · exact Or.inl (g.explicitProxyPreservedBase_mono hbase he)
  · exact Or.inr (g.completionProxyPreservedBase_mono hbase hc)

theorem causeForBase_mono (g : ExecutionGraph Byte)
    {base larger : Rel Nat} (hbase : Rel.Subset base larger)
    {b : PhysicalByte} {x y : Nat}
    (h : g.causeForBase base b x y) :
    g.causeForBase larger b x y := by
  rcases h with hp | ⟨z, ho, hp⟩
  · exact Or.inl (g.proxyPreservedBaseFor_mono hbase hp)
  · exact Or.inr ⟨z, ho, g.proxyPreservedBaseFor_mono hbase hp⟩


theorem source_proxy_bridge_same_cta (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (x f : Nat) (proxy : Proxy)
    (h : g.sourceProxyBridge base b x f proxy) : g.sameCTA x f := by
  obtain ⟨_,_,_,_,_,_,_,_,hcta,_,_⟩ := h
  exact hcta

theorem destination_proxy_bridge_same_cta (g : ExecutionGraph Byte) (base : Rel Nat)
    (b : PhysicalByte) (f y : Nat) (proxy : Proxy)
    (h : g.destinationProxyBridge base b f y proxy) : g.sameCTA f y := by
  obtain ⟨_,_,_,_,_,_,_,_,hcta,_,_⟩ := h
  exact hcta


end ExecutionGraph
end PTX.Model
