import Kernels.TwoThreadAdd.NativeRunFrameProof
namespace TwoThreadAdd.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

/-- Actual complete source events in an extended checked environment. Extra
Observer sites are kept intact, including physical aliases of parameter storage. -/
theorem complete_event_memory_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (op : MemoryOperation SymbolicByte)
    (h : (e.toGraph rf co sc).memory? id=some op) :
    (∃ (t : Tid) (slot : Fin 3) (value : BitVec 64),
      op=dataOperation t .load (some (parameterAccess slot value)) none) ∨
    (∃ (t : Tid) (d : ThreadData),d.valid p t ∧
      ((op=dataOperation t .load (some d.readA) none ∧
          (e.toGraph rf co sc).event? id=some (dataEvent t 9 .load (some d.readA) none)) ∨
       (op=dataOperation t .load (some d.readB) none ∧
          (e.toGraph rf co sc).event? id=some (dataEvent t 10 .load (some d.readB) none)) ∨
       (op=dataOperation t .store none (some d.writeC) ∧
          (e.toGraph rf co sc).event? id=some (dataEvent t 12 .store none (some d.writeC))))) ∨
    (∃ site ∈ e.domain.sites,
      op=⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
        some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ ∧
      (e.toGraph rf co sc).event? id=some (observerEvent geometry.launch site (e.observed site.physical))) := by
  cases he : (e.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.memory?,he] at h
  | some event =>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using h
    have hmem : event ∈ e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event
      cases hm
    · obtain ⟨tc,htc⟩:=(e.execution.event_mem event).mp hraw
      change ThreadCoord geometry at tc
      rw [coord_normal_form tc] at htc
      obtain ⟨d,hd,_,_,_,hfinal⟩:=complete_run_normal_form p profile tc.localThread.x
        (e.execution.oracle (coord tc.localThread.x)) (e.execution.steps (coord tc.localThread.x))
        ((complete_iff p profile initial a b pre larger extension e.execution).mpr complete (coord tc.localThread.x))
      change event ∈ (e.execution.finalState (coord tc.localThread.x)).events at htc
      rw [← finalState_eq p profile initial a b pre larger extension e.execution (coord tc.localThread.x)] at htc
      change event ∈ (MachineState.run program geometry (coord tc.localThread.x) profile (memory p)
        (e.execution.oracle (coord tc.localThread.x)) (e.execution.steps (coord tc.localThread.x))).events at htc
      rw [hfinal] at htc
      change event ∈ d.events (show Tid from tc.localThread.x) at htc
      simp only [ThreadData.events,List.mem_cons,List.not_mem_nil,or_false] at htc
      rcases htc with hstart | ha | hb | hc | hA | hB | hC | hexit
      · subst event;cases hm
      · subst event;exact Or.inl ⟨tc.localThread.x,0,d.a,(Option.some.inj hm).symm⟩
      · subst event;exact Or.inl ⟨tc.localThread.x,1,d.b,(Option.some.inj hm).symm⟩
      · subst event;exact Or.inl ⟨tc.localThread.x,2,d.c,(Option.some.inj hm).symm⟩
      · subst event;exact Or.inr (Or.inl ⟨tc.localThread.x,d,hd,Or.inl ⟨(Option.some.inj hm).symm,rfl⟩⟩)
      · subst event;exact Or.inr (Or.inl ⟨tc.localThread.x,d,hd,Or.inr (Or.inl ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
      · subst event;exact Or.inr (Or.inl ⟨tc.localThread.x,d,hd,Or.inr (Or.inr ⟨(Option.some.inj hm).symm,rfl⟩)⟩)
      · subst event;cases hm
    · subst event;cases hm
    · obtain ⟨site,hs,heq⟩:=List.mem_map.mp hobs
      subst event
      exact Or.inr (Or.inr ⟨site,hs,(Option.some.inj hm).symm,rfl⟩)


theorem complete_write_provenance (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (d : ThreadData),d.valid p t ∧
      (e.toGraph rf co sc).event? id=some (dataEvent t 12 .store none (some d.writeC)) ∧
      d.writeC.atPhysical larger.layout byte value := by
  obtain ⟨op,hop,access,haccess,hphysical⟩:=h
  have hc:=complete_event_memory_cases p profile initial a b pre larger extension e complete rf co sc id op hop
  rcases hc with ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases haccess
  · rcases hkind with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,hevent⟩
    · cases haccess
    · cases haccess
    · have heq:=Option.some.inj haccess
      subst access
      exact ⟨t,d,hd,hevent,hphysical⟩
  · cases haccess


theorem complete_parameter_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨3,offset⟩ value := by
  intro hw
  obtain ⟨t,d,hd,_,physical⟩:=complete_write_provenance p profile initial a b pre larger extension e complete rf co sc
    id ⟨3,offset⟩ value hw
  have oldPhysical := (extension.memoryAccess_physical_iff (thread t) .global
    (d.c + TwoThreadAdd.Unified.offset t) ⟨4,by decide,integerBytes 4 (d.left+d.right)⟩
    4 d.writeC hd.2.2 ⟨3,offset⟩ value).mpr physical
  obtain ⟨address,hvalue,hlayout⟩ := oldPhysical
  have hshape:=actual_global4_shape p t (d.c+TwoThreadAdd.Unified.offset t) (d.left+d.right) d.writeC hd.2.2
  have hc : d.writeC.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  exact global_byte_not_parameter p address ⟨3,offset⟩ (hc.1.trans hshape.1) hlayout rfl


theorem complete_parameter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨3,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact complete_parameter_unwritten p profile initial a b pre larger extension e complete rf co sc offset w v hw
  · exact complete_parameter_unwritten p profile initial a b pre larger extension e complete rf co sc offset w v hw


theorem raw_event_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (event : Event SymbolicByte)
    (h : event ∈ e.execution.events) : event ∈ e.events := by
  simp only [ObservedExecution.events]
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h))


theorem complete_exit_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (t : Tid) :
    ∃ id,(e.toGraph rf co sc).event? id=
      some ⟨.program ⟨thread t,13,0,0⟩,.threadExit⟩ := by
  obtain ⟨d,_,_,_,_,hfinal⟩:=complete_run_normal_form p profile t
    (e.execution.oracle (coord t)) (e.execution.steps (coord t)) ((complete_iff p profile initial a b pre larger extension e.execution).mpr complete (coord t))
  have ht : (⟨.program ⟨thread t,13,0,0⟩,.threadExit⟩ : Event SymbolicByte) ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [← finalState_eq p profile initial a b pre larger extension e.execution (coord t)]
    change _ ∈ (MachineState.run program geometry (coord t) profile (memory p)
      (e.execution.oracle (coord t)) (e.execution.steps (coord t))).events
    rw [hfinal,final_events]
    simp [ThreadData.events]
  have he:=raw_event_in_observed p profile initial a b pre larger extension e _ ((e.execution.event_mem _).mpr ⟨coord t,ht⟩)
  exact List.mem_iff_getElem?.mp he


theorem end_event_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) :
    ∃ id,(e.toGraph rf co sc).event? id=
      some ⟨.boundary geometry.launch,.boundary .kernelEnd⟩ := by
  have hmem : (⟨.boundary geometry.launch,.boundary .kernelEnd⟩ : Event SymbolicByte) ∈ e.events := by
    simp [ObservedExecution.events,extendedKernel,kernel]
  exact List.mem_iff_getElem?.mp hmem


theorem write_cause_to_observer (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
    (read write : Nat) (site : GlobalObservationSite) (hs : site ∈ e.domain.sites)
    (he : (e.toGraph rf co sc).event? read=some (observerEvent geometry.launch site (e.observed site.physical)))
    (written : SymbolicByte)
    (hw : (e.toGraph rf co sc).toByteGraph.writes write site.physical written) :
    (e.toGraph rf co sc).wgmmaAwareCause barriers mbarriers site.physical write read := by
  let g:=e.toGraph rf co sc
  obtain ⟨t,d,hd,hewrite,address,hvalue,hlayout⟩:=
    complete_write_provenance p profile initial a b pre larger extension e complete rf co sc write site.physical written hw
  have hc : d.writeC.footprint.contains address := by
    by_contra hn
    simp [MemoryAccess.atAddress,hn] at hvalue
  have hm : g.memory? write=some (dataOperation t .store none (some d.writeC)) := by
    simp [g,ExecutionGraph.memory?,hewrite,dataEvent,Event.memory?]
  have hr : g.memory? read=some
      ⟨.observer geometry.launch,.load,⟨.relaxed,some .sys,.generic⟩,
       some ⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,none⟩ := by
    simp [g,ExecutionGraph.memory?,he,observerEvent,Event.memory?]
  obtain ⟨exit,hexit⟩:=complete_exit_event p profile initial a b pre larger extension e complete rf co sc t
  obtain ⟨finish,hfinish⟩:=end_event_exists p profile initial a b pre larger extension e rf co sc
  have hwaddress : g.accessesAddress write address site.physical :=
    ⟨hlayout,_,d.writeC,hm,Or.inr rfl,hc⟩
  have hraddress : g.accessesAddress read site.address site.physical :=
    ⟨e.domain.resolved site hs,_,⟨singletonFootprint site.address,fun _=>e.observed site.physical⟩,
      hr,Or.inl rfl,by simp [singletonFootprint,Footprint.contains]⟩
  have hpo : g.po write exit := by
    refine ⟨⟨thread t,12,0,0⟩,⟨thread t,13,0,0⟩,?_,?_,rfl,by change 12<13 ∨ 12=13 ∧ 0<0;decide⟩
    · simp [g,ExecutionGraph.programPoint,hewrite,dataEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [g,ExecutionGraph.programPoint,hexit,Event.programPoint,EventOrigin.programPoint]
  have hdone : g.completionSW exit finish :=
    Or.inl ⟨_,_,⟨thread t,13,0,0⟩,geometry.launch,hexit,hfinish,rfl,rfl,rfl,rfl,
      LaunchGeometry.threadId_launch geometry (coord t)⟩
  have hobs : g.completionSW finish read :=
    Or.inr (Or.inl ⟨_,_,geometry.launch,site.address,hfinish,he,rfl,rfl,rfl,⟨_,rfl⟩⟩)
  have hord:=g.completion_cause_from_exit barriers site.physical write exit finish read address site.address
    .generic .generic hwaddress hraddress ⟨_,hm,rfl⟩ ⟨_,hr,rfl⟩ (by decide) hpo hdone hobs
  exact g.copy_aware_cause_subset_wgmma_cause barriers mbarriers site.physical
    (g.ordinary_cause_subset_copy_aware_cause barriers mbarriers site.physical hord)


/-- Only bytes actually read by ld.param are classified. Extra global aliases
of the parameter allocation remain allowed; no global-image disjointness is assumed. -/
theorem parameter_access_allocation (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (slot : Fin 3) (value : BitVec 64) (byte : PhysicalByte) (readValue : SymbolicByte)
    (h : (parameterAccess slot value).atPhysical larger.layout byte readValue) : byte.allocation=3 := by
  rw [MemoryAccess.atPhysical_iff_index] at h
  obtain ⟨i,mapped,_⟩ := h
  have indexBound := i.isLt
  have slotBound := slot.isLt
  have baseBound := parameterOffset_nat slot
  have byteNat : ((parameterAccess slot value).footprint.byteAt i).offset.toNat =
      8 * slot.val + i.val := by
    simp only [parameterAccess,Footprint.byteAt]
    rw [BitVec.toNat_ofNat]
    rw [baseBound]
    exact Nat.mod_eq_of_lt (by change i.val < 8 at indexBound; omega)
  have old : (memory p).layout ((parameterAccess slot value).footprint.byteAt i) =
      some ⟨3,8 * slot.val + i.val⟩ := by
    change (if ((parameterAccess slot value).footprint.byteAt i).offset.toNat < 24
      then some (⟨3,((parameterAccess slot value).footprint.byteAt i).offset.toNat⟩ : PhysicalByte) else none) = _
    rw [byteNat,if_pos (show 8 * slot.val + i.val < 24 by
      change i.val < 8 at indexBound;omega)]
  have same := Option.some.inj ((extension.layout _ _ old).symm.trans mapped)
  exact (congrArg PhysicalByte.allocation same).symm

section MemoryRegime
variable (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (barriers : BarrierMatching) (mbarriers : MBarrierMatching)
local notation "g" => e.toGraph rf co sc
local notation "cause" => ExecutionGraph.wgmmaAwareCause (e.toGraph rf co sc) barriers mbarriers
include pre extension complete


theorem parameter_operation_no_race (id : Nat) (t : Tid) (slot : Fin 3) (value : BitVec 64)
    (hm : (g).memory? id=some (dataOperation t .load (some (parameterAccess slot value)) none)) :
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
    exact complete_parameter_unwritten p profile initial a b pre larger extension e complete rf co sc offset write written hw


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
    exact write_cause_to_observer p profile initial a b pre larger extension e complete rf co sc barriers mbarriers
      id write site hs he written hw


theorem complete_operation_memory_regime (id : Nat) (op : MemoryOperation SymbolicByte)
    (hm : (g).memory? id=some op) :
    (∀ other,¬(g).toByteGraph.dataRace (g).po cause id other ∧
      ¬(g).toByteGraph.dataRace (g).po cause other id) ∨
    (op.wellFormed ∧ ∀ access,(op.read=some access ∨ op.write=some access) →
      access.footprint.size=4 ∧ access.footprint.base.toNat%4=0) := by
  rcases complete_event_memory_cases p profile initial a b pre larger extension e complete rf co sc id op hm with
    ⟨t,slot,value,rfl⟩ | ⟨t,d,hd,hkind⟩ | ⟨site,hs,rfl,he⟩
  · exact Or.inl (parameter_operation_no_race p profile initial a b pre larger extension e complete rf co sc barriers mbarriers
      id t slot value hm)
  · right
    have hA:=actual_global4_shape p t (d.a+offset t) d.left d.readA hd.1
    have hB:=actual_global4_shape p t (d.b+offset t) d.right d.readB hd.2.1
    have hC:=actual_global4_shape p t (d.c+offset t) (d.left+d.right) d.writeC hd.2.2
    rcases hkind with ⟨rfl,_⟩ | ⟨rfl,_⟩ | ⟨rfl,_⟩
    all_goals constructor
    all_goals try { simp [dataOperation,MemoryOperation.wellFormed,MemoryAttributes.wellFormed] }
    all_goals intro access ha
    all_goals simp only [dataOperation] at ha
    all_goals rcases ha with ha | ha
    all_goals cases ha
    all_goals first
      | exact ⟨hA.2.1,hA.2.2⟩
      | exact ⟨hB.2.1,hB.2.2⟩
      | exact ⟨hC.2.1,hC.2.2⟩
  · exact Or.inl (observer_operation_no_race p profile initial a b pre larger extension e complete rf co sc barriers mbarriers id site hs he)


theorem complete_no_mixed_size_race : (g).toByteGraph.noMixedSizeRace (g).po cause := by
  intro x y hrace
  have hraceCopy:=hrace
  obtain ⟨byte,hconflict,_,_,_⟩:=hraceCopy
  obtain ⟨mx,ny,accessA,accessB,hxm,hyn,_,_,hov⟩:=hconflict.2.1
  rcases complete_operation_memory_regime p profile initial a b pre larger extension e complete rf co sc barriers mbarriers x mx hxm with hx | ⟨hm,hsx⟩
  · exact False.elim ((hx y).1 hrace)
  · rcases complete_operation_memory_regime p profile initial a b pre larger extension e complete rf co sc barriers mbarriers y ny hyn with hy | ⟨hn,hsy⟩
    · exact False.elim ((hy x).2 hrace)
    · exact ByteGraph.uniformSize_of_aligned_overlap (g).toByteGraph x y mx ny 4 hxm hyn hm hn hsx hsy hconflict.2.1


end MemoryRegime
#print axioms complete_event_memory_cases
#print axioms complete_write_provenance
#print axioms complete_parameter_unwritten
#print axioms write_cause_to_observer
#print axioms parameter_access_allocation
#print axioms complete_no_mixed_size_race
end TwoThreadAdd.Unified.NativeFrame
