import Kernels.MoERouting.MemoryEventsProof
namespace MoERouting
open PTX.Model
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
theorem raw_event_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (event : Event SymbolicByte)
    (h : event ∈ e.execution.events) : event ∈ e.events := by
  simp only [ObservedExecution.events]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))

theorem complete_exit_event_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (hd : d.valid p thread)
    (hfinal : e.execution.finalState thread=d.final p thread) :
    ∃ id,(e.toGraph rf co sc).event? id=some (exitEvent p thread d.exitInstruction) := by
  have ht : exitEvent p thread d.exitInstruction ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,final_events p thread d hd]
    simp [ThreadData.events]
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

theorem complete_memory_proxy_generic (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte) (h : (e.toGraph rf co sc).memory? id=some op) :
    op.attributes.proxy=.generic := by
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op h with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,d,hd,ha,hfinal,left,right,read0,read1,write,ho,hkind⟩ | ⟨site,hs,rfl,he⟩
  · rfl
  · rcases hkind with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> rfl
  · rfl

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
  obtain ⟨thread,d,left,right,input0,input1,output,hd,ha,ho,hfinal,hout,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial e complete rf co sc write site.physical written hw
  obtain ⟨op,hm,access,hwrite,address,hvalue,hlayout⟩:=hw
  change g.memory? write=some op at hm
  have hproxy:=complete_memory_proxy_generic p profile initial e complete rf co sc write op hm
  have hc : access.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hr : g.memory? read=some
      ⟨.observer (geometry p).launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [g,ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  obtain ⟨exit,hexit⟩:=complete_exit_event_for_data p profile initial e rf co sc thread d hd hfinal
  obtain ⟨finish,hfinish⟩:=end_event_exists p profile initial e rf co sc
  have hwaddress : g.accessesAddress write address site.physical :=
    ⟨hlayout,op,access,hm,Or.inr hwrite,hc⟩
  have hraddress : g.accessesAddress read site.address site.physical :=
    ⟨e.domain.resolved site hs,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
      hr,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
  have hpo : g.po write exit := by
    refine ⟨⟨(geometry p).threadId thread,19,0,0⟩,
      ⟨(geometry p).threadId thread,d.exitInstruction,0,0⟩,?_,?_,rfl,Or.inl ?_⟩
    · simp [g,ExecutionGraph.programPoint,hout,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [g,ExecutionGraph.programPoint,hexit,exitEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ThreadData.exitInstruction,ho]
  have hdone : g.completionSW exit finish :=
    Or.inl ⟨_,_,⟨(geometry p).threadId thread,d.exitInstruction,0,0⟩,(geometry p).launch,
      hexit,hfinish,rfl,rfl,rfl,rfl,LaunchGeometry.threadId_launch (geometry p) thread⟩
  have hobs : g.completionSW finish read :=
    Or.inr (Or.inl ⟨_,_,(geometry p).launch,site.address,hfinish,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have hord:=g.completion_cause_from_exit barriers site.physical write exit finish read address site.address
    .generic .generic hwaddress hraddress ⟨op,hm,hproxy⟩ ⟨_,hr,rfl⟩ (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause barriers mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause barriers mbarriers site.physical hord)

#print axioms write_cause_to_observer


theorem parameter_access_allocation (p : Params) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (answer : ParameterArgument slot) (byte : PhysicalByte)
    (value : SymbolicByte)
    (h : (parameterAccess p slot answer.encoded answer.size).atPhysical (memory p).layout byte value) :
    byte.allocation=3 := by
  obtain ⟨i,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hr:=parameter_byte_resolves p slot answer.encoded answer.size i
  exact congrArg PhysicalByte.allocation (Option.some.inj (hl.symm.trans hr))

section MemoryRegime
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
local notation "g" => e.toGraph rf co sc
local notation "cause" => ExecutionGraph.wgmmaAwareCause (e.toGraph rf co sc) barriers mbarriers
include complete

theorem parameter_operation_no_race (id : Nat) (thread : ThreadCoord (geometry p))
    (slot : ParameterSlot) (answer : ParameterArgument slot)
    (hm : (g).memory? id=some (parameterOperation p thread slot answer)) :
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
    have hb:=parameter_access_allocation p thread slot answer byte readValue hphysical
    rcases byte with ⟨allocation,offset⟩
    change allocation=3 at hb
    subst allocation
    exact complete_parameter_unwritten p profile initial e complete rf co sc offset write written hw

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
    have hb:=observer_access_physical_unique (memory p).layout site (e.observed site.physical)
      byte readValue (e.domain.resolved site hs) hphysical
    rw [hb.1] at hw ⊢
    exact write_cause_to_observer p profile initial e complete rf co sc barriers mbarriers
      id write site hs he written hw

theorem complete_operation_memory_regime (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : (g).memory? id=some op) :
    (∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id) ∨
    (op.wellFormed ∧ ∀ access,(op.read=some access ∨ op.write=some access) →
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0) := by
  rcases complete_event_memory_cases p profile initial e complete rf co sc id op hm with
    ⟨thread,slot,answer,rfl⟩ | ⟨thread,d,hd,ha,hf,left,right,read0,read1,write,ho,hkind⟩ | ⟨site,hs,rfl,he⟩
  · exact Or.inl (parameter_operation_no_race p profile initial e complete rf co sc barriers mbarriers
      id thread slot answer hm)
  · right
    have hvalid:=hd.2.2.2.2
    rw [ho] at hvalid
    rcases hkind with ⟨rfl,he⟩ | ⟨rfl,he⟩ | ⟨rfl,he⟩
    · have hshape:=actual_global4_shape p thread _ _ rfl read0 hvalid.2.1
      constructor
      · simp [inputOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · have heq : access=read0 := (Option.some.inj hr).symm
          subst access;exact hshape.2
        · cases hw
    · have hshape:=actual_global4_shape p thread _ _ rfl read1 hvalid.2.2.1
      constructor
      · simp [inputOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · have heq : access=read1 := (Option.some.inj hr).symm
          subst access;exact hshape.2
        · cases hw
    · have hshape:=actual_global4_shape p thread _ _ rfl write hvalid.2.2.2
      constructor
      · simp [outputOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed]
      · intro access h
        rcases h with hr | hw
        · cases hr
        · have heq : access=write := (Option.some.inj hw).symm
          subst access;exact hshape.2
  · exact Or.inl (observer_operation_no_race p profile initial e complete rf co sc barriers mbarriers
      id site hs he)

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
#print axioms complete_no_mixed_size_race



end MoERouting
