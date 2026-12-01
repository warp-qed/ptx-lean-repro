import Common.PTX.ComponentConsistency

namespace PTX.Tests.DirectionalProxy
open PTX.Model

structure Config where
  releaseEnabled : Bool := true
  acquireEnabled : Bool := true
  releaseScope : Scope := .gpu
  acquireScope : Scope := .gpu
  shiftedRange : Bool := false
  foreignAcquire : Bool := false

def ctaA : CTAId := ⟨⟨0,0,0⟩,0⟩
def ctaB : CTAId := ⟨⟨0,0,0⟩,1⟩
def producer : ThreadId := ⟨ctaA,0,⟨0,by decide⟩⟩
def consumer : ThreadId := ⟨ctaB,0,⟨0,by decide⟩⟩
def point (thread : ThreadId) (instruction : Nat) : ProgramPoint := ⟨thread,instruction,0,0⟩
def acquiringThread (c : Config) : ThreadId := if c.foreignAcquire then producer else consumer
def acquiringPoint (c : Config) : ProgramPoint :=
  if c.foreignAcquire then point producer 3 else point consumer 1
def map : TensorMap2D := ⟨.u8,256,16,1,16,16,1,1,.none⟩
def descriptorAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,0,128,by decide,by decide⟩,fun i => .tensorMapFragment map i⟩
def flagAccess : MemoryAccess SymbolicByte :=
  ⟨⟨.global 0,1024,4,by decide,by decide⟩,fun _ => .bits 1⟩
def descriptorWrite : MemoryOperation SymbolicByte :=
  ⟨.gpuThread producer,.store,⟨.weak,none,.generic⟩,none,some descriptorAccess⟩
def descriptorRead : MemoryOperation SymbolicByte :=
  ⟨.gpuThread consumer,.load,⟨.weak,none,.tensormap⟩,some descriptorAccess,none⟩
def genericDescriptorRead : MemoryOperation SymbolicByte :=
  ⟨.gpuThread consumer,.load,⟨.weak,none,.generic⟩,some descriptorAccess,none⟩
def flagWrite : MemoryOperation SymbolicByte :=
  ⟨.gpuThread producer,.store,⟨.relaxed,some .gpu,.generic⟩,none,some flagAccess⟩
def flagRead : MemoryOperation SymbolicByte :=
  ⟨.gpuThread consumer,.load,⟨.relaxed,some .gpu,.generic⟩,some flagAccess,none⟩
def acquireRange (shifted : Bool) : Footprint :=
  if shifted then ⟨.global 0,64,128,by decide,by decide⟩
  else ⟨.global 0,0,128,by decide,by decide⟩
def releaseFence (scope : Scope) : ProxyFence :=
  ⟨.generic,.tensormap,.release,some scope,.global 0,none⟩
def acquireFence (c : Config) : ProxyFence :=
  ⟨.generic,.tensormap,.acquire,some c.acquireScope,.global 0,some (acquireRange c.shiftedRange)⟩
def releaseEvent (c : Config) : Event SymbolicByte :=
  ⟨.program (point producer 1),
    if c.releaseEnabled then .proxyFence (releaseFence c.releaseScope) else .aliasFence⟩
def acquireEvent (c : Config) : Event SymbolicByte :=
  ⟨.program (acquiringPoint c),
    if c.acquireEnabled then .proxyFence (acquireFence c) else .aliasFence⟩
def descriptorEvent : Event SymbolicByte :=
  ⟨.asynchronous consumer 2 1 0,.memory descriptorRead⟩
def descriptorIssue : AsyncIssueRecord := ⟨⟨consumer,2,1⟩,.group .bulkCopy⟩

def graph (c : Config) : ExecutionGraph SymbolicByte :=
  { events := [
      ⟨.program (point producer 0),.memory descriptorWrite⟩,
      releaseEvent c,
      ⟨.program (point producer 2),.memory flagWrite⟩,
      ⟨.program (point consumer 0),.memory flagRead⟩,
      acquireEvent c,
      ⟨.program (point consumer 2),.asyncIssue descriptorIssue⟩,
      descriptorEvent,⟨.program (point consumer 3),.memory genericDescriptorRead⟩]
    layout := fun address => match address.space with
      | .global 0 => some ⟨0,address.offset.toNat⟩
      | _ => none
    initial := fun _ => .bits 0
    rf := fun byte source read => byte = ⟨0,1024⟩ ∧ source = .event 2 ∧ read = 3
    co := fun _ _ _ => False
    sc := fun _ _ => False }

theorem actual_proxy_fences (c : Config) (id : Nat) (p : ProgramPoint) (f : ProxyFence)
    (h : (graph c).proxyFence? id = some (p,f)) :
    (id = 1 ∧ c.releaseEnabled = true ∧ p = point producer 1 ∧ f = releaseFence c.releaseScope) ∨
      (id = 4 ∧ c.acquireEnabled = true ∧ p = acquiringPoint c ∧ f = acquireFence c) := by
  cases hr : c.releaseEnabled <;> cases ha : c.acquireEnabled <;>
    rcases id with _ | (_ | (_ | (_ | (_ | (_ | (_ | (_ | id))))))) <;>
    simp_all [ExecutionGraph.proxyFence?,ExecutionGraph.event?,graph,
      releaseEvent,acquireEvent,descriptorEvent]

theorem emitted_proxy_fences_are_supported (c : Config) (id : Nat)
    (p : ProgramPoint) (f : ProxyFence)
    (h : (graph c).proxyFence? id = some (p,f)) : f.supportedFor p.thread := by
  rcases actual_proxy_fences c id p f h with ⟨rfl,_,rfl,rfl⟩ | ⟨rfl,_,rfl,rfl⟩
  · exact ⟨rfl,rfl,⟨c.releaseScope,rfl⟩,rfl,rfl⟩
  · have hdevice : (acquiringPoint c).thread.cta.cluster.device = 0 := by
      cases hc : c.foreignAcquire <;>
        simp [acquiringPoint,hc,point,producer,consumer,ctaA,ctaB]
    refine ⟨rfl,rfl,?_,c.acquireScope,acquireRange c.shiftedRange,rfl,rfl,?_,?_⟩
    · change ProxyFenceDomain.global 0 = .global (acquiringPoint c).thread.cta.cluster.device
      rw [hdevice]
    · cases c.shiftedRange <;> rfl
    · cases c.shiftedRange <;> rw [hdevice] <;> rfl

theorem matched_directional_fences_have_actual_ids
    (c : Config) (release acquire : Nat) (ax ay : ByteAddress)
    (h : (graph c).directionalProxyFences release acquire ax ay) :
    release = 1 ∧ acquire = 4 := by
  obtain ⟨rp,ap,rf,af,hr,ha,hmode,rest⟩ := h
  rcases actual_proxy_fences c release rp rf hr with ⟨rfl,_,rfl,rfl⟩ | ⟨rfl,_,rfl,rfl⟩ <;>
    rcases actual_proxy_fences c acquire ap af ha with ⟨rfl,_,rfl,rfl⟩ | ⟨rfl,_,rfl,rfl⟩ <;>
    simp_all [releaseFence,acquireFence]

theorem relaxed_flag_pair_is_morally_strong :
    flagWrite.morallyStrong (graph {}).po 2 3 flagRead := by
  refine ⟨Or.inr (Or.inr ⟨.gpu,.gpu,rfl,rfl,rfl,rfl⟩),rfl,?_⟩
  intro a b ha hb
  simp [flagWrite,flagRead] at ha hb
  subst a
  subst b
  exact ⟨rfl,rfl,rfl⟩

theorem actual_relaxed_flag_relay :
    (graph {}).directionalProxyRelay 1 4 2 3 := by
  have hw : (graph {}).strongWrite 2 :=
    ⟨⟨.program (point producer 2),.memory flagWrite⟩,rfl,flagWrite,flagAccess,.gpu,rfl,rfl,rfl⟩
  have hr : (graph {}).strongRead 3 :=
    ⟨⟨.program (point consumer 0),.memory flagRead⟩,rfl,flagRead,flagAccess,.gpu,
      rfl,rfl,by decide,rfl⟩
  exact ⟨hw,hr,⟨flagWrite,rfl,rfl⟩,⟨flagRead,rfl,rfl⟩,
    ⟨point producer 1,point producer 2,rfl,rfl,rfl,by decide⟩,
    ⟨point consumer 0,point consumer 1,rfl,rfl,rfl,by decide⟩,
    .direct ⟨flagWrite,flagRead,rfl,rfl,relaxed_flag_pair_is_morally_strong⟩
      ⟨⟨0,1024⟩,rfl,rfl,rfl⟩⟩

theorem proper_fences_match_scope_and_range :
    (graph {}).directionalProxyFences 1 4 ⟨.global 0,0⟩ ⟨.global 0,0⟩ := by
  refine ⟨point producer 1,point consumer 1,releaseFence .gpu,acquireFence {},
    rfl,rfl,⟨rfl,rfl⟩,⟨Or.inl ⟨rfl,rfl⟩,Or.inl ⟨rfl,rfl⟩⟩,
    ⟨rfl,acquireRange false,rfl,rfl⟩,
    ⟨Or.inr ⟨.gpu,rfl,rfl⟩,Or.inr ⟨.gpu,rfl,rfl⟩⟩,?_,?_⟩
  · exact ⟨rfl,True.intro⟩
  · exact ⟨rfl,rfl,by decide,by decide⟩

theorem proper_pair_publishes_descriptor
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    (graph {}).directionalProxyPreservedBase
      ((graph {}).wgmmaAwareBaseCausality barriers mbarriers) ⟨0,0⟩ 0 6 := by
  let g := graph {}
  refine ⟨⟨.global 0,0⟩,⟨.global 0,0⟩,1,4,?_,?_,
    ⟨descriptorWrite,rfl,rfl⟩,⟨descriptorRead,rfl,rfl⟩,
    proper_fences_match_scope_and_range,?_,?_,
    Or.inr ⟨2,3,actual_relaxed_flag_relay⟩,Or.inl rfl,?_⟩
  · exact ⟨rfl,descriptorWrite,descriptorAccess,rfl,Or.inr rfl,rfl,by decide,by decide⟩
  · exact ⟨rfl,descriptorRead,descriptorAccess,rfl,Or.inl rfl,rfl,by decide,by decide⟩
  · exact ⟨acquireEvent {},descriptorEvent,consumer,consumer,rfl,rfl,rfl,rfl,rfl⟩
  · exact g.po_into_wgmma_base barriers mbarriers
      ⟨point producer 0,point producer 1,rfl,rfl,rfl,by decide⟩
  · have h45 : g.wgmmaAwareBaseCausality barriers mbarriers 4 5 :=
      g.po_into_wgmma_base barriers mbarriers
        ⟨point consumer 1,point consumer 2,rfl,rfl,rfl,by decide⟩
    have hi : g.asyncIssueOrder 5 6 :=
      ⟨⟨point consumer 2,descriptorIssue,descriptorEvent,rfl,rfl,rfl⟩,rfl,
        point consumer 2,descriptorIssue,rfl,by decide⟩
    have h56 : g.copyAwareBaseCausality barriers mbarriers 5 6 :=
      Rel.TC.edge (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hi)))))
    exact Rel.tc_trans h45 (g.copy_aware_base_subset_wgmma_base barriers mbarriers h56)

theorem proper_pair_is_in_integrated_cause
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching) :
    (graph {}).wgmmaAwareCause barriers mbarriers ⟨0,0⟩ 0 6 :=
  Or.inl (Or.inl (Or.inl (Or.inr (proper_pair_publishes_descriptor barriers mbarriers))))

/- These are scoped/ranged publication event tests, not a complete
tensor-map editing kernel or a full-Consistent source execution witness. -/

theorem missing_release_cannot_publish (base : Rel Nat) :
    ¬ (graph { releaseEnabled := false }).directionalProxyPreservedBase base ⟨0,0⟩ 0 6 := by
  rintro ⟨ax,ay,release,acquire,hx,hy,hpx,hpy,hf,rest⟩
  obtain ⟨rp,ap,rf,af,hr,ha,hmode,rest⟩ := hf
  rcases actual_proxy_fences { releaseEnabled := false } release rp rf hr with
    ⟨_,hen,_,_⟩ | ⟨_,_,_,rfl⟩
  · cases hen
  · have hm := hmode.1
    cases hm

theorem missing_acquire_cannot_publish (base : Rel Nat) :
    ¬ (graph { acquireEnabled := false }).directionalProxyPreservedBase base ⟨0,0⟩ 0 6 := by
  rintro ⟨ax,ay,release,acquire,hx,hy,hpx,hpy,hf,rest⟩
  obtain ⟨rp,ap,rf,af,hr,ha,hmode,rest⟩ := hf
  rcases actual_proxy_fences { acquireEnabled := false } acquire ap af ha with
    ⟨_,_,_,rfl⟩ | ⟨_,hen,_,_⟩
  · have hm := hmode.2
    cases hm
  · cases hen

theorem release_scope_must_include_acquirer (base : Rel Nat) :
    ¬ (graph { releaseScope := .cta }).directionalProxyPreservedBase base ⟨0,0⟩ 0 6 := by
  rintro ⟨ax,ay,release,acquire,hx,hy,hpx,hpy,hf,rest⟩
  obtain ⟨rfl,rfl⟩ := matched_directional_fences_have_actual_ids
    { releaseScope := .cta } release acquire ax ay hf
  obtain ⟨rp,ap,rf,af,hr,ha,hmode,hdir,hrange,hscope,hcover⟩ := hf
  have hre : (rp,rf) = (point producer 1,releaseFence .cta) := Option.some.inj hr.symm
  have hae : (ap,af) = (point consumer 1,acquireFence { releaseScope := .cta }) :=
    Option.some.inj ha.symm
  cases hre
  cases hae
  have hs := hscope.1
  simp [releaseFence,ProxyFence.scopeAllows,Scope.includesParticipant,Scope.includes,
    point,producer,consumer,ctaA,ctaB] at hs

theorem acquire_scope_must_include_releaser (base : Rel Nat) :
    ¬ (graph { acquireScope := .cta }).directionalProxyPreservedBase base ⟨0,0⟩ 0 6 := by
  rintro ⟨ax,ay,release,acquire,hx,hy,hpx,hpy,hf,rest⟩
  obtain ⟨rfl,rfl⟩ := matched_directional_fences_have_actual_ids
    { acquireScope := .cta } release acquire ax ay hf
  obtain ⟨rp,ap,rf,af,hr,ha,hmode,hdir,hrange,hscope,hcover⟩ := hf
  have hre : (rp,rf) = (point producer 1,releaseFence .gpu) := Option.some.inj hr.symm
  have hae : (ap,af) = (point consumer 1,acquireFence { acquireScope := .cta }) :=
    Option.some.inj ha.symm
  cases hre
  cases hae
  have hs := hscope.2
  simp [acquireFence,ProxyFence.scopeAllows,Scope.includesParticipant,Scope.includes,
    point,producer,consumer,ctaA,ctaB] at hs

theorem acquire_must_be_in_the_reading_cta (base : Rel Nat) :
    ¬ (graph { foreignAcquire := true }).directionalProxyPreservedBase base ⟨0,0⟩ 0 6 := by
  rintro ⟨ax,ay,release,acquire,hx,hy,hpx,hpy,hf,hcta,rest⟩
  obtain ⟨rfl,rfl⟩ := matched_directional_fences_have_actual_ids
    { foreignAcquire := true } release acquire ax ay hf
  simp [ExecutionGraph.sameCTA,ExecutionGraph.event?,graph,acquireEvent,acquiringPoint,
    descriptorEvent,point,EventOrigin.participant,producer,consumer,ctaA,ctaB] at hcta

theorem descriptor_read_byte_zero_address (c : Config) (address : ByteAddress)
    (h : (graph c).accessesAddress 6 address ⟨0,0⟩) :
    address.space = .global 0 ∧ address.offset.toNat = 0 := by
  obtain ⟨hl,op,access,hop,hfacet,hcontains⟩ := h
  have heq : op = descriptorRead := Option.some.inj hop.symm
  subst op
  simp [descriptorRead] at hfacet
  subst access
  have hspace : address.space = .global 0 := hcontains.1
  simp [graph,hspace] at hl
  exact ⟨hspace,hl⟩

theorem acquire_range_must_cover_the_actual_byte (base : Rel Nat) :
    ¬ (graph { shiftedRange := true }).directionalProxyPreservedBase base ⟨0,0⟩ 0 6 := by
  rintro ⟨ax,ay,release,acquire,hx,hy,hpx,hpy,hf,rest⟩
  obtain ⟨rfl,rfl⟩ := matched_directional_fences_have_actual_ids
    { shiftedRange := true } release acquire ax ay hf
  obtain ⟨rp,ap,rf,af,hr,ha,hmode,hdir,hrange,hscope,hcover⟩ := hf
  have hae : (ap,af) = (point consumer 1,acquireFence { shiftedRange := true }) :=
    Option.some.inj ha.symm
  cases hae
  have hzero := (descriptor_read_byte_zero_address { shiftedRange := true } ay hy).2
  have hge := hcover.2.2.2.1
  change 64 ≤ ay.offset.toNat at hge
  omega

theorem directional_acquire_does_not_target_generic_reads (c : Config) (base : Rel Nat) :
    ¬ (graph c).directionalProxyPreservedBase base ⟨0,0⟩ 0 7 := by
  rintro ⟨ax,ay,release,acquire,hx,hy,hpx,hpy,rest⟩
  have hgeneric : (graph c).memoryProxy 7 .generic := ⟨genericDescriptorRead,rfl,rfl⟩
  have heq := (graph c).memoryProxy_unique 7 .tensormap .generic hpy hgeneric
  cases heq


end PTX.Tests.DirectionalProxy
