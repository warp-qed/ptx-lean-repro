import Kernels.FlashAttention.MemoryWellFormedProof
namespace FlashAttention
open PTX.Model

theorem graph_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (thread : ThreadCoord (geometry p)) (event : Event SymbolicByte),
      event∈e.execution.threadEvents thread ∧ (e.toGraph rf co sc).event? id=some event ∧
      event.memory?=some op) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have hmem : event∈e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨thread,ht⟩:=(e.execution.event_mem event).mp hraw
      exact Or.inl ⟨thread,event,ht,rfl,hm⟩
    · subst event;cases hm
    · obtain ⟨site,hs,hevent⟩:=List.mem_map.mp hobs
      subst event
      exact Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩

theorem raw_memory_facts (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte) (op : MemoryOperation SymbolicByte)
    (ht : event∈e.execution.threadEvents thread) (hm : event.memory?=some op) :
    op.wellFormed ∧ MemoryRegime p op ∧
      ∃ point,event.origin=.program point ∧ point.thread=(geometry p).threadId thread ∧
        point.instruction<retiredClock (e.execution.finalState thread) := by
  exact ⟨run_memory_well_formed (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread)
      event op ht hm,
    run_memory_regime (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread) event op ht hm,
    run_memory_origins (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread) event op ht hm⟩

theorem raw_event_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (event : Event SymbolicByte)
    (h : event ∈ e.execution.events) : event ∈ e.events := by
  simp only [ObservedExecution.events]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem complete_exit_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) :
    ∃ id,(e.toGraph rf co sc).event? id=some
      ⟨.program ⟨(geometry p).threadId thread,retiredClock (e.execution.finalState thread),0,0⟩,.threadExit⟩ := by
  have ht := run_records_exit (initial:=initial) p profile thread (e.execution.oracle thread) (e.execution.steps thread)
    (complete thread)
  have he:=raw_event_in_observed p profile initial e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  exact List.mem_iff_getElem?.mp he

theorem end_event_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ id,(e.toGraph rf co sc).event? id=
      some ⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ := by
  have hmem : (⟨.boundary (geometry p).launch,.boundary .kernelEnd⟩ : Event SymbolicByte) ∈ e.events := by
    simp [ObservedExecution.events,kernel]
  exact List.mem_iff_getElem?.mp hmem

theorem write_global_shape (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (hm : (e.toGraph rf co sc).memory? id=some op) (hw : op.write=some access) :
    access.footprint.space=.global p.launch.device ∧ access.footprint.size=4 ∧
      access.footprint.base.toNat%4=0 := by
  rcases graph_memory_cases p profile initial e rf co sc id op hm with
    ⟨thread,event,ht,he,hmem⟩ | ⟨site,hs,rfl,he⟩
  · obtain ⟨hwell,⟨hproxy,hregime⟩,horigin⟩:=raw_memory_facts p profile initial e thread event op ht hmem
    rcases hregime with ⟨_,hnone,_⟩ | hglobal
    · rw [hnone] at hw;cases hw
    · exact hglobal access (Or.inr hw)
  · cases hw

theorem write_cause_to_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (read write : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (e.toGraph rf co sc).event? read=
      some (observerEvent (geometry p).launch site (e.observed site.physical)))
    (written : SymbolicByte) (hw : (e.toGraph rf co sc).toByteGraph.writes write site.physical written) :
    (e.toGraph rf co sc).wgmmaAwareCause barriers mbarriers site.physical write read := by
  let g:=e.toGraph rf co sc
  obtain ⟨op,hm,access,hwrite,address,hvalue,hlayout⟩:=hw
  change g.memory? write=some op at hm
  rcases graph_memory_cases p profile initial e rf co sc write op hm with
    ⟨thread,event,ht,heid,hmem⟩ | ⟨other,hother,rfl,heid⟩
  · obtain ⟨hwell,⟨hproxy,hregime⟩,point,hpoint,hthread,hbound⟩:=
      raw_memory_facts p profile initial e thread event op ht hmem
    have hc : access.footprint.contains address := by
      by_contra hn
      simp [MemoryAccess.atAddress,hn] at hvalue
    have hr : g.memory? read=some
        ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
          some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
      simp [g,ExecutionGraph.memory?,he,observerEvent,Event.memory?]
    obtain ⟨exit,hexit⟩:=complete_exit_event p profile initial e complete rf co sc thread
    obtain ⟨finish,hfinish⟩:=end_event_exists p profile initial e rf co sc
    have hwaddress : g.accessesAddress write address site.physical :=
      ⟨hlayout,op,access,hm,Or.inr hwrite,hc⟩
    have hraddress : g.accessesAddress read site.address site.physical :=
      ⟨e.domain.resolved site hs,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
        hr,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
    have hpo : g.po write exit := by
      refine ⟨point,⟨(geometry p).threadId thread,retiredClock (e.execution.finalState thread),0,0⟩,
        ?_,?_,hthread,Or.inl hbound⟩
      · simp [g,ExecutionGraph.programPoint,heid,Event.programPoint,hpoint,EventOrigin.programPoint]
      · simp [g,ExecutionGraph.programPoint,hexit,Event.programPoint,EventOrigin.programPoint]
    have hdone : g.completionSW exit finish :=
      Or.inl ⟨_,_,_,(geometry p).launch,hexit,hfinish,rfl,rfl,rfl,rfl,
        LaunchGeometry.threadId_launch (geometry p) thread⟩
    have hobs : g.completionSW finish read :=
      Or.inr (Or.inl ⟨_,_,(geometry p).launch,site.address,hfinish,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
    have hord:=g.completion_cause_from_exit barriers site.physical write exit finish read address site.address
      .generic .generic hwaddress hraddress ⟨op,hm,hproxy⟩ ⟨_,hr,rfl⟩ (by decide) hpo hdone hobs
    exact g.copy_aware_cause_subset_wgmma_cause barriers mbarriers site.physical
      (g.ordinary_cause_subset_copy_aware_cause barriers mbarriers site.physical hord)
  · cases hwrite
#print axioms graph_memory_cases
#print axioms raw_memory_facts
#print axioms raw_event_in_observed
#print axioms complete_exit_event
#print axioms end_event_exists
#print axioms write_global_shape
#print axioms write_cause_to_observer

theorem global_byte_not_parameter {initial : InitialMemory} (p : Params) (address : ByteAddress) (byte : PhysicalByte)
    (hspace : address.space=.global p.launch.device)
    (h : (memory (initial:=initial) p).layout address=some byte) : byte.allocation≠4 := by
  simp only [memory,hspace] at h
  split at h
  · split at h
    · cases h;simp
    · split at h
      · cases h;simp
      · split at h
        · cases h;simp
        · split at h
          · cases h;simp
          · cases h
  · cases h

theorem parameter_access_allocation {initial : InitialMemory} (p : Params) (access : MemoryAccess SymbolicByte)
    (hspace : access.footprint.space=.kernelParam p.launch.device p.launch.grid)
    (byte : PhysicalByte) (value : SymbolicByte)
    (h : access.atPhysical (memory (initial:=initial) p).layout byte value) : byte.allocation=4 := by
  obtain ⟨address,hvalue,hlayout⟩:=h
  have hc : access.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hs:=hc.1.trans hspace
  simp only [memory,hs] at hlayout
  split at hlayout
  · cases hlayout;rfl
  · cases hlayout

theorem parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨4,offset⟩ value := by
  intro hw
  obtain ⟨operation,hm,access,hwrite,address,hvalue,hlayout⟩:=hw
  obtain ⟨hspace,_,_⟩:=write_global_shape p profile initial e rf co sc id operation access hm hwrite
  have hc : access.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  exact global_byte_not_parameter (initial:=initial) p address ⟨4,offset⟩ (hc.1.trans hspace) hlayout rfl

theorem parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨4,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact parameter_unwritten p profile initial e rf co sc offset w v hw
  · exact parameter_unwritten p profile initial e rf co sc offset w v hw

section MemoryRegime
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
local notation "g" => e.toGraph rf co sc
local notation "cause" => ExecutionGraph.wgmmaAwareCause (e.toGraph rf co sc) barriers mbarriers

theorem parameter_operation_no_race (id : Nat) (operation : MemoryOperation SymbolicByte)
    (read : MemoryAccess SymbolicByte) (hread : operation.read=some read)
    (hwrite : operation.write=none)
    (hspace : read.footprint.space=.kernelParam p.launch.device p.launch.grid)
    (hm : (g).memory? id=some operation) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  apply ByteGraph.readonly_no_race_of_unwritten_reads
  · intro byte written hw
    obtain ⟨op,hop,access,hw,_⟩:=hw
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst op
    rw [hwrite] at hw;cases hw
  · intro byte readValue hr write written hw
    obtain ⟨op,hop,access,hr,hphysical⟩:=hr
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst op
    have heq:=Option.some.inj (hr.symm.trans hread)
    subst access
    have hb:=parameter_access_allocation (initial:=initial) p read hspace byte readValue hphysical
    rcases byte with ⟨allocation,offset⟩
    change allocation=4 at hb
    subst allocation
    exact parameter_unwritten p profile initial e rf co sc offset write written hw

include complete in
theorem observer_operation_no_race (id : Nat) (site : GlobalObservationSite)
    (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent (geometry p).launch site (e.observed site.physical))) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  have hm : (g).memory? id=some
      ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  apply ByteGraph.readonly_no_race_of_incoming_causes
  · intro byte written hw
    obtain ⟨operation,hop,access,hwrite,_⟩:=hw
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hwrite
  · intro byte readValue hr write written hw
    obtain ⟨operation,hop,access,hread,hphysical⟩:=hr
    have heq:=Option.some.inj (hop.symm.trans hm)
    subst operation
    cases hread
    have hb:=observer_access_physical_unique (memory (initial:=initial) p).layout site (e.observed site.physical)
      byte readValue (e.domain.resolved site hs) hphysical
    rw [hb.1] at hw ⊢
    exact write_cause_to_observer p profile initial e complete rf co sc barriers mbarriers
      id write site hs he written hw

include complete in
theorem complete_operation_memory_regime (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : (g).memory? id=some op) :
    (∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id) ∨
    (op.wellFormed ∧ ∀ access,(op.read=some access ∨ op.write=some access) →
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0) := by
  rcases graph_memory_cases p profile initial e rf co sc id op hm with
    ⟨thread,event,ht,he,hmem⟩ | ⟨site,hs,rfl,he⟩
  · obtain ⟨hwell,⟨hproxy,hregime⟩,horigin⟩:=raw_memory_facts p profile initial e thread event op ht hmem
    rcases hregime with ⟨hkind,hwrite,read,hread,hspace⟩ | hglobal
    · exact Or.inl (parameter_operation_no_race p profile initial e rf co sc barriers mbarriers
        id op read hread hwrite hspace hm)
    · exact Or.inr ⟨hwell,fun access ha=>(hglobal access ha).2⟩
  · exact Or.inl (observer_operation_no_race p profile initial e complete rf co sc barriers mbarriers
      id site hs he)

include complete in
theorem complete_no_mixed_size_race : (g).toByteGraph.noMixedSizeRace (g).po cause := by
  intro x y hrace
  have hraceCopy:=hrace
  obtain ⟨byte,hconflict,_,_,_⟩:=hraceCopy
  obtain ⟨mx,ny,a,b,hxm,hyn,_,_,hov⟩:=hconflict.2.1
  rcases complete_operation_memory_regime p profile initial e complete rf co sc barriers mbarriers x mx hxm with hx | ⟨hm,hsx⟩
  · exact False.elim ((hx y).1 hrace)
  · rcases complete_operation_memory_regime p profile initial e complete rf co sc barriers mbarriers y ny hyn with hy | ⟨hn,hsy⟩
    · exact False.elim ((hy x).2 hrace)
    · exact ByteGraph.uniformSize_of_aligned_overlap (g).toByteGraph x y mx ny 4 hxm hyn hm hn hsx hsy hconflict.2.1
end MemoryRegime
#print axioms global_byte_not_parameter
#print axioms parameter_access_allocation
#print axioms parameter_unwritten
#print axioms parameter_untainted
#print axioms parameter_operation_no_race
#print axioms observer_operation_no_race
#print axioms complete_operation_memory_regime
#print axioms complete_no_mixed_size_race
end FlashAttention
