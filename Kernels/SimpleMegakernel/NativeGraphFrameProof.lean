import Kernels.SimpleMegakernel.NativeCandidateFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

/-- Real expanded graph classification,including the atomic counter and all
additional Observer bytes. No global/parameter physical-image separation is assumed. -/
theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (t : Tid) (slot : Fin 3) (value : BitVec 64),op=parameterOperation t slot value) ∨
    (∃ (t : Tid) (d : ThreadData),d.valid p t ∧ d.matchesLaunchAndQueries p (e.execution.oracle (coord t)) ∧
      e.execution.finalState (coord t)=d.final t ∧
      ((op=atomicOperation t d.read d.write ∧
          (e.toGraph rf co sc).event? id=some (atomicEvent t d.read d.write)) ∨
       (∃ access,d.outcome=.x access ∧ op=storeOperation t access ∧
          (e.toGraph rf co sc).event? id=some (storeEvent t 8 access)) ∨
       (∃ access,d.outcome=.y access ∧ op=storeOperation t access ∧
          (e.toGraph rf co sc).event? id=some (storeEvent t 10 access)))) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent geometry.launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none=>simp [ExecutionGraph.memory?,he] at h
  | some event=>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have hmem : event ∈ e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨tc,htc⟩:=(e.execution.event_mem event).mp hraw
      change ThreadCoord geometry at tc
      rw [coord_normal_form tc] at htc
      obtain ⟨d,hd,ha,hfinal⟩ := complete_data p profile initial pre larger extension e complete tc.block.x
      have hf : e.execution.finalState (coord tc.block.x)=d.final tc.block.x := hfinal
      change event ∈ (e.execution.finalState (coord tc.block.x)).events at htc
      rw [hfinal] at htc
      rw [final_events d (show Tid from tc.block.x)] at htc
      simp only [ThreadData.events,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at htc
      rcases htc with (hcore | hjob) | hexit
      · rcases hcore with hstart | hA | hB | hC | hatomic
        · subst event;cases hm
        · subst event;exact Or.inl ⟨tc.block.x,0,d.a,(Option.some.inj hm).symm⟩
        · subst event;exact Or.inl ⟨tc.block.x,1,d.b,(Option.some.inj hm).symm⟩
        · subst event;exact Or.inl ⟨tc.block.x,2,d.c,(Option.some.inj hm).symm⟩
        · subst event
          exact Or.inr (Or.inl ⟨tc.block.x,d,hd,ha,hf,Or.inl ⟨(Option.some.inj hm).symm,rfl⟩⟩)
      · cases ho : d.outcome with
        | x access=>
          simp only [ho,List.mem_singleton] at hjob
          subst event
          exact Or.inr (Or.inl ⟨tc.block.x,d,hd,ha,hf,Or.inr (Or.inl ⟨access,ho,(Option.some.inj hm).symm,rfl⟩)⟩)
        | y access=>
          simp only [ho,List.mem_singleton] at hjob
          subst event
          exact Or.inr (Or.inl ⟨tc.block.x,d,hd,ha,hf,Or.inr (Or.inr ⟨access,ho,(Option.some.inj hm).symm,rfl⟩)⟩)
        | noJob=>simp [ho] at hjob
      · subst event;cases hm
    · subst event;cases hm
    · obtain ⟨site,hs,heq⟩:=List.mem_map.mp hobs
      subst event
      exact Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩)


theorem complete_write_global_access (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (raw : BitVec 64) (word : Word) (access : MemoryAccess SymbolicByte),
      MachineState.makeMemoryAccess (memory p) (thread t) .global raw ⟨4,by decide,integerBytes 4 word⟩ 4=.ok access ∧
      access.atPhysical (memory p).layout byte value := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical larger.layout byte value at hphysical
  rcases complete_event_memory_cases p profile initial pre larger extension e complete rf co sc id op hm with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases hw
  · rcases hkind with ⟨rfl,_⟩ | ⟨job,ho,rfl,_⟩ | ⟨job,ho,rfl,_⟩
    · cases hw
      exact ⟨t,d.a,d.ticket+1,d.write,hd.2.1,
        (extension.memoryAccess_physical_iff (thread t) .global d.a
          ⟨4,by decide,integerBytes 4 (d.ticket+1)⟩ 4 d.write hd.2.1 byte value).mpr hphysical⟩
    · cases hw
      have hjob:=hd.2.2
      rw [ho] at hjob
      exact ⟨t,d.b,1,access,hjob.2,
        (extension.memoryAccess_physical_iff (thread t) .global d.b
          ⟨4,by decide,integerBytes 4 (1 : Word)⟩ 4 access hjob.2 byte value).mpr hphysical⟩
    · cases hw
      have hjob:=hd.2.2
      rw [ho] at hjob
      exact ⟨t,d.c,2,access,hjob.2,
        (extension.memoryAccess_physical_iff (thread t) .global d.c
          ⟨4,by decide,integerBytes 4 (2 : Word)⟩ 4 access hjob.2 byte value).mpr hphysical⟩
  · cases hw

theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value := by
  intro hw
  obtain ⟨t,raw,word,access,hm,address,hvalue,hlayout⟩:=
    complete_write_global_access p profile initial pre larger extension e complete rf co sc id ⟨3,offset⟩ value hw
  have hshape:=actual_global4_shape p t raw word access hm
  have hc : access.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  exact global_byte_not_parameter p address ⟨3,offset⟩ (hc.1.trans hshape.1) hlayout rfl

theorem complete_parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨3,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact complete_parameter_unwritten p profile initial pre larger extension e complete rf co sc offset w v hw
  · exact complete_parameter_unwritten p profile initial pre larger extension e complete rf co sc offset w v hw


theorem raw_event_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (event : Event SymbolicByte)
    (h : event ∈ e.execution.events) : event ∈ e.events := by
  simp only [ObservedExecution.events]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem end_event_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ id,(e.toGraph rf co sc).event? id=
      some ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ := by
  have hmem : (⟨.boundary geometry.launch,.boundary .kernelEnd⟩ : Event SymbolicByte) ∈ e.events := by
    simp [ObservedExecution.events,extendedKernel,kernel]
  exact List.mem_iff_getElem?.mp hmem

theorem complete_memory_proxy_generic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    op.attributes.proxy=.generic := by
  rcases complete_event_memory_cases p profile initial pre larger extension e complete rf co sc id op h with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · rfl
  · rcases hkind with ⟨rfl,_⟩ | ⟨access,_,rfl,_⟩ | ⟨access,_,rfl,_⟩ <;> rfl
  · rfl

theorem complete_write_program_point (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (d : ThreadData) (index : Nat),d.valid p t ∧ d.matchesLaunchAndQueries p (e.execution.oracle (coord t)) ∧
      e.execution.finalState (coord t)=d.final t ∧
      (e.toGraph rf co sc).programPoint id=some ⟨thread t,index,0,0⟩ ∧ index<d.exitIndex := by
  obtain ⟨op,hm,access,hw,_⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  rcases complete_event_memory_cases p profile initial pre larger extension e complete rf co sc id op hm with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases hw
  · rcases hkind with ⟨rfl,he⟩ | ⟨job,ho,rfl,he⟩ | ⟨job,ho,rfl,he⟩
    · refine ⟨t,d,4,hd,ha,hf,?_,?_⟩
      · simp [ExecutionGraph.programPoint,he,atomicEvent,Event.programPoint,EventOrigin.programPoint]
      · cases ho : d.outcome <;> simp [ThreadData.exitIndex,ho]
    · refine ⟨t,d,8,hd,ha,hf,?_,?_⟩
      · simp [ExecutionGraph.programPoint,he,storeEvent,Event.programPoint,EventOrigin.programPoint]
      · simp [ThreadData.exitIndex,ho]
    · refine ⟨t,d,10,hd,ha,hf,?_,?_⟩
      · simp [ExecutionGraph.programPoint,he,storeEvent,Event.programPoint,EventOrigin.programPoint]
      · simp [ThreadData.exitIndex,ho]
  · cases hw

theorem complete_exit_event_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (t : Tid) (d : ThreadData) (hfinal : e.execution.finalState (coord t)=d.final t) :
    ∃ id,(e.toGraph rf co sc).event? id=some (exitEvent t d.exitIndex) := by
  have ht : exitEvent t d.exitIndex ∈ e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [hfinal,final_events]
    simp [ThreadData.events]
  have he:=raw_event_in_observed p profile initial pre larger extension e _ ((e.execution.event_mem _).mpr ⟨coord t,ht⟩)
  exact List.mem_iff_getElem?.mp he

theorem write_cause_to_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (read write : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (e.toGraph rf co sc).event? read=some (observerEvent geometry.launch site (e.observed site.physical)))
    (written : SymbolicByte) (hw : (e.toGraph rf co sc).toByteGraph.writes write site.physical written) :
    (e.toGraph rf co sc).wgmmaAwareCause barriers mbarriers site.physical write read := by
  let g:=e.toGraph rf co sc
  obtain ⟨t,d,index,hd,ha,hfinal,hpoint,hbound⟩:=
    complete_write_program_point p profile initial pre larger extension e complete rf co sc write site.physical written hw
  obtain ⟨op,hm,access,hwrite,address,hvalue,hlayout⟩:=hw
  change g.memory? write=some op at hm
  have hproxy:=complete_memory_proxy_generic p profile initial pre larger extension e complete rf co sc write op hm
  have hc : access.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hr : g.memory? read=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [g,ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  obtain ⟨exit,hexit⟩:=complete_exit_event_for_data p profile initial pre larger extension e rf co sc t d hfinal
  obtain ⟨finish,hfinish⟩:=end_event_exists p profile initial pre larger extension e rf co sc
  have hwaddress : g.accessesAddress write address site.physical := ⟨hlayout,op,access,hm,Or.inr hwrite,hc⟩
  have hraddress : g.accessesAddress read site.address site.physical :=
    ⟨e.domain.resolved site hs,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
      hr,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
  have hpo : g.po write exit := by
    refine ⟨⟨thread t,index,0,0⟩,⟨thread t,d.exitIndex,0,0⟩,hpoint,?_,rfl,Or.inl hbound⟩
    simp [g,ExecutionGraph.programPoint,hexit,exitEvent,Event.programPoint,EventOrigin.programPoint]
  have hdone : g.completionSW exit finish :=
    Or.inl ⟨_,_,⟨thread t,d.exitIndex,0,0⟩,geometry.launch,hexit,hfinish,rfl,rfl,rfl,rfl,
      LaunchGeometry.threadId_launch geometry (coord t)⟩
  have hobs : g.completionSW finish read :=
    Or.inr (Or.inl ⟨_,_,geometry.launch,site.address,hfinish,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have hord:=g.completion_cause_from_exit barriers site.physical write exit finish read address site.address
    .generic .generic hwaddress hraddress ⟨op,hm,hproxy⟩ ⟨_,hr,rfl⟩ (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause barriers mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause barriers mbarriers site.physical hord)


section MemoryRegime
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
local notation "g" => e.toGraph rf co sc
local notation "cause" => ExecutionGraph.wgmmaAwareCause (e.toGraph rf co sc) barriers mbarriers
include pre extension complete

theorem parameter_operation_no_race (id : Nat) (t : Tid) (slot : Fin 3) (value : BitVec 64)
    (hm : (g).memory? id=some (parameterOperation t slot value)) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  apply ByteGraph.readonly_no_race_of_unwritten_reads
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
    have hb:=parameter_access_allocation p larger extension slot value byte readValue hphysical
    rcases byte with ⟨allocation,offset⟩
    change allocation=3 at hb
    subst allocation
    exact complete_parameter_unwritten p profile initial pre larger extension e complete rf co sc offset write written hw

theorem observer_operation_no_race (id : Nat) (site : GlobalObservationSite)
    (hs : site ∈ e.domain.sites)
    (he : (g).event? id=some (observerEvent geometry.launch site (e.observed site.physical))) :
    ∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id := by
  have hm : (g).memory? id=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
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
    have hb:=observer_access_physical_unique larger.layout site (e.observed site.physical)
      byte readValue (e.domain.resolved site hs) hphysical
    rw [hb.1] at hw ⊢
    exact write_cause_to_observer p profile initial pre larger extension e complete rf co sc barriers mbarriers
      id write site hs he written hw

theorem complete_operation_memory_regime (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : (g).memory? id=some op) :
    (∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id) ∨
    (op.wellFormed ∧ ∀ access,(op.read=some access ∨ op.write=some access) →
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0) := by
  rcases complete_event_memory_cases p profile initial pre larger extension e complete rf co sc id op hm with
    ⟨t,slot,value,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,he⟩
  · exact Or.inl (parameter_operation_no_race p profile initial pre larger extension e complete rf co sc barriers mbarriers id t slot value hm)
  · right
    rcases hkind with ⟨rfl,_⟩ | ⟨job,ho,rfl,_⟩ | ⟨job,ho,rfl,_⟩
    · have hR:=actual_global4_shape p t d.a d.ticket d.read hd.1
      have hW:=actual_global4_shape p t d.a (d.ticket+1) d.write hd.2.1
      have hoverlap:=MachineState.makeMemoryAccess_same_interval (memory p) (thread t) .global d.a
        ⟨4,by decide,integerBytes 4 d.ticket⟩ ⟨4,by decide,integerBytes 4 (d.ticket+1)⟩ 4 d.read d.write rfl hd.1 hd.2.1
      constructor
      · simp [atomicOperation,MemoryOperation.wellFormed,MemoryOperation.isRMW,MemoryAttributes.wellFormed,hoverlap]
      · intro access h
        rcases h with hr | hw
        · have heq:=Option.some.inj hr
          subst access
          exact ⟨hR.2.1,hR.2.2⟩
        · have heq:=Option.some.inj hw
          subst access
          exact ⟨hW.2.1,hW.2.2⟩
    · have hjob:=hd.2.2
      rw [ho] at hjob
      have hshape:=actual_global4_shape p t d.b 1 job hjob.2
      constructor
      · simp [storeOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · cases hr
        · have heq:=Option.some.inj hw
          subst access
          exact ⟨hshape.2.1,hshape.2.2⟩
    · have hjob:=hd.2.2
      rw [ho] at hjob
      have hshape:=actual_global4_shape p t d.c 2 job hjob.2
      constructor
      · simp [storeOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · cases hr
        · have heq:=Option.some.inj hw
          subst access
          exact ⟨hshape.2.1,hshape.2.2⟩
  · exact Or.inl (observer_operation_no_race p profile initial pre larger extension e complete rf co sc barriers mbarriers id site hs he)

theorem complete_no_mixed_size_race : (g).toByteGraph.noMixedSizeRace (g).po cause := by
  intro x y hrace
  have hraceCopy:=hrace
  obtain ⟨byte,hconflict,_,_,_⟩:=hraceCopy
  obtain ⟨mx,ny,a,b,hxm,hyn,_,_,hov⟩:=hconflict.2.1
  rcases complete_operation_memory_regime p profile initial pre larger extension e complete rf co sc barriers mbarriers x mx hxm with hx | ⟨hm,hsx⟩
  · exact False.elim ((hx y).1 hrace)
  · rcases complete_operation_memory_regime p profile initial pre larger extension e complete rf co sc barriers mbarriers y ny hyn with hy | ⟨hn,hsy⟩
    · exact False.elim ((hy x).2 hrace)
    · exact ByteGraph.uniformSize_of_aligned_overlap (g).toByteGraph x y mx ny 4 hxm hyn hm hn hsx hsy hconflict.2.1

end MemoryRegime
#print axioms complete_event_memory_cases
#print axioms complete_write_global_access
#print axioms complete_parameter_unwritten
#print axioms write_cause_to_observer
#print axioms complete_no_mixed_size_race
end SimpleMegakernel.Unified.NativeFrame
