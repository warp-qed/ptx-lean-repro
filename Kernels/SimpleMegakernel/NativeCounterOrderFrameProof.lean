import Kernels.SimpleMegakernel.NativeCounterFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

theorem pre_cell_layout (p : Params) (initial : InitialMemory) (pre : Pre p initial)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (cell : Cell) (delta : Nat) (hdelta : delta<4) :
    larger.layout ⟨.global 0,BitVec.ofNat 64 (p.base cell+delta)⟩=some ⟨allocation cell,delta⟩ :=
  extension.layout _ _ (SimpleMegakernel.Unified.pre_cell_layout p initial pre cell delta hdelta)

theorem consistent_ticket_pair (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete) :
    (e.execution.oracle (coord 0) 0=.scalar (.bits 32 (0 : Word)) ∧
      e.execution.oracle (coord 1) 0=.scalar (.bits 32 (1 : Word))) ∨
    (e.execution.oracle (coord 0) 0=.scalar (.bits 32 (1 : Word)) ∧
      e.execution.oracle (coord 1) 0=.scalar (.bits 32 (0 : Word))) := by
  obtain ⟨w,hw⟩:=Consistent.witness consistent
  obtain ⟨vx,x,hox,hx,rx,wx⟩:=complete_counter_event p profile initial pre larger extension e consistent complete w.rf w.co w.sc 0
  obtain ⟨vy,y,hoy,hy,ry,wy⟩:=complete_counter_event p profile initial pre larger extension e consistent complete w.rf w.co w.sc 1
  have hne : (0 : Tid)≠1 := by decide
  have hid:=counter_event_ids_distinct p initial pre (w.graph e) 0 1 vx vy x y hne hx hy
  have strong:=counter_events_strong p initial pre (w.graph e) 0 1 vx vy x y hx hy
  have noMixed:=complete_no_mixed_size_race p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws noMixed
  rcases laws.coherenceComparability ⟨0,0⟩ x y (integerBytes 4 (vx+1) 0) (integerBytes 4 (vy+1) 0)
      hid (wx 0) (wy 0) strong with hxy | hyx
  · obtain ⟨rfl,rfl⟩:=tickets_of_co p profile initial pre larger extension e consistent complete w hw 0 1 vx vy x y hne hx hy rx ry wx wy hxy
    exact Or.inl ⟨hox,hoy⟩
  · obtain ⟨rfl,rfl⟩:=tickets_of_co p profile initial pre larger extension e consistent complete w hw 1 0 vy vx y x
      (Ne.symm hne) hy hx ry rx wy wx hyx
    exact Or.inr ⟨hox,hoy⟩

theorem counter_co_all_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (tx ty : Tid) (vx vy : Word) (x y : Nat) (hne : tx≠ty)
    (hx : (w.graph e).event? x=some (counterEvent p initial pre tx vx))
    (hy : (w.graph e).event? y=some (counterEvent p initial pre ty vy))
    (wx : ∀ i : Fin 4,(w.graph e).toByteGraph.writes x ⟨0,i.val⟩ (integerBytes 4 (vx+1) i))
    (wy : ∀ i : Fin 4,(w.graph e).toByteGraph.writes y ⟨0,i.val⟩ (integerBytes 4 (vy+1) i))
    (co : (w.graph e).co ⟨0,0⟩ (.event x) (.event y)) :
    ∀ i : Fin 4,(w.graph e).co ⟨0,i.val⟩ (.event x) (.event y) := by
  let g:=w.graph e
  have laws:=hw.enabled_memory_laws
    (complete_no_mixed_size_race p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers)
  have sxy:=counter_events_strong p initial pre g tx ty vx vy x y hx hy
  have syx:=counter_events_strong p initial pre g ty tx vy vx y x hy hx
  have hid:=counter_event_ids_distinct p initial pre g tx ty vx vy x y hne hx hy
  intro i
  rcases laws.coherenceComparability ⟨0,i.val⟩ x y _ _ hid (wx i) (wy i) sxy with hxy | hyx
  · exact hxy
  · exact False.elim (ByteGraph.strong_communication_two_cycle_forbidden g.toByteGraph g.po
      laws.scPerLocation x y sxy syx ⟨⟨0,0⟩,Or.inr (Or.inl co)⟩ ⟨⟨0,i.val⟩,Or.inr (Or.inl hyx)⟩)

theorem consistent_counter_order (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (hw : CandidateConstraints e w) :
    ∃ (first last : Tid) (x y : Nat),first≠last ∧
      (w.graph e).event? x=some (counterEvent p initial pre first 0) ∧
      (w.graph e).event? y=some (counterEvent p initial pre last 1) ∧
      (∀ i : Fin 4,(w.graph e).co ⟨0,i.val⟩ (.event x) (.event y)) ∧
      (∀ i : Fin 4,(w.graph e).toByteGraph.writes x ⟨0,i.val⟩ (integerBytes 4 1 i)) ∧
      (∀ i : Fin 4,(w.graph e).toByteGraph.writes y ⟨0,i.val⟩ (integerBytes 4 2 i)) := by
  obtain ⟨vx,x,_,hx,rx,wx⟩:=complete_counter_event p profile initial pre larger extension e consistent complete w.rf w.co w.sc 0
  obtain ⟨vy,y,_,hy,ry,wy⟩:=complete_counter_event p profile initial pre larger extension e consistent complete w.rf w.co w.sc 1
  have hne : (0 : Tid)≠1 := by decide
  have hid:=counter_event_ids_distinct p initial pre (w.graph e) 0 1 vx vy x y hne hx hy
  have strong:=counter_events_strong p initial pre (w.graph e) 0 1 vx vy x y hx hy
  have laws:=hw.enabled_memory_laws
    (complete_no_mixed_size_race p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers)
  rcases laws.coherenceComparability ⟨0,0⟩ x y _ _ hid (wx 0) (wy 0) strong with hxy | hyx
  · have all:=counter_co_all_bytes p profile initial pre larger extension e consistent complete w hw 0 1 vx vy x y hne hx hy wx wy hxy
    obtain ⟨rfl,rfl⟩:=tickets_of_co p profile initial pre larger extension e consistent complete w hw 0 1 vx vy x y hne hx hy rx ry wx wy hxy
    exact ⟨0,1,x,y,hne,hx,hy,all,wx,wy⟩
  · have all:=counter_co_all_bytes p profile initial pre larger extension e consistent complete w hw 1 0 vy vx y x (Ne.symm hne) hy hx wy wx hyx
    obtain ⟨rfl,rfl⟩:=tickets_of_co p profile initial pre larger extension e consistent complete w hw 1 0 vy vx y x (Ne.symm hne) hy hx ry rx wy wx hyx
    exact ⟨1,0,y,x,Ne.symm hne,hy,hx,all,wy,wx⟩

theorem cell_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cell : Cell) (i : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨allocation cell,i.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨allocation cell,i.val⟩ (e.observed ⟨allocation cell,i.val⟩) := by
  have hlayout:=pre_cell_layout p initial pre larger extension cell i.val i.isLt
  have hcover:=e.domain.covers 0 (BitVec.ofNat 64 (p.base cell+i.val)) ⟨allocation cell,i.val⟩ hlayout
  obtain ⟨site,hs,hphysical⟩:=List.mem_map.mp hcover
  have hmem : observerEvent geometry.launch site (e.observed site.physical) ∈ e.observerEvents :=
    List.mem_map.mpr ⟨site,hs,rfl⟩
  have hglobal : observerEvent geometry.launch site (e.observed site.physical) ∈ e.events :=
    List.mem_append_right _ hmem
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hglobal
  refine ⟨site,hs,hphysical,id,hid,?_⟩
  obtain ⟨op,access,hm,hr,hphysicalRead⟩:=e.observer_reads_site site hs
  refine ⟨op,?_,access,hr,?_⟩
  · change e.events[id]?.bind Event.memory?=some op
    rw [hid]
    exact hm
  · change access.atPhysical larger.layout ⟨allocation cell,i.val⟩ (e.observed ⟨allocation cell,i.val⟩)
    change access.atPhysical larger.layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead

theorem consistent_counter_final (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete) (i : Fin 4) :
    e.observe ⟨0,i.val⟩=integerBytes 4 2 i := by
  obtain ⟨w,hw⟩:=consistent.witness
  let g:=w.graph e
  have laws:=hw.enabled_memory_laws
    (complete_no_mixed_size_race p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers)
  obtain ⟨first,last,x,y,hne,hx,hy,hco,wx,wy⟩:=consistent_counter_order p profile initial pre larger extension e consistent complete w hw
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩:=cell_observer_read p profile initial pre larger extension e w.rf w.co w.sc .counter i
  have hfree:=observer_operation_no_race p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers read site hs hreadEvent
  have huntainted : ¬g.toByteGraph.tainted g.po (w.cause e) read ⟨0,i.val⟩ := by
    rintro (⟨other,written,_,hrace,_⟩ | ⟨other,latest,written,lastValue,ho,hl,hrace,_⟩)
    · exact (hfree other).1 hrace
    · obtain ⟨tw,dw,_,_,_,hew,_⟩:=consistent_counter_write p profile initial pre larger extension e consistent complete w.rf w.co w.sc other i written ho
      obtain ⟨tl,dl,_,_,_,hel,_⟩:=consistent_counter_write p profile initial pre larger extension e consistent complete w.rf w.co w.sc latest i lastValue hl
      obtain ⟨_,_,_,_,hnotstrong⟩:=hrace
      exact hnotstrong (counter_events_strong p initial pre g tw tl dw.ticket dl.ticket other latest hew hel)
  have hvis : (w.cause e) ⟨0,i.val⟩ y read := by
    have hws : g.toByteGraph.writes y site.physical (integerBytes 4 2 i) := by simpa only [hphysical,allocation] using wy i
    have hv:=write_cause_to_observer p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
      read y site hs hreadEvent (integerBytes 4 2 i) hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers ⟨0,i.val⟩ y read
    simpa only [hphysical,allocation] using hv
  have hlatest : ∀ source,g.toByteGraph.sourceExists ⟨0,i.val⟩ source →
      source=.event y ∨ g.co ⟨0,i.val⟩ source (.event y) := by
    intro source hsource
    rcases counter_source_cases p profile initial pre larger extension e consistent complete w hw first last 0 1 x y hne hx hy i source hsource with
      rfl | rfl | rfl
    · exact Or.inr (laws.coherenceStructure.2.2.2 ⟨0,i.val⟩ y _ (wy i))
    · exact Or.inr (hco i)
    · exact Or.inl rfl
  have hv:=ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read y ⟨0,i.val⟩ (e.observed ⟨0,i.val⟩)
    (integerBytes 4 2 i) hread huntainted (wy i)
    (fun value h=>counter_write_value p initial pre larger extension g rfl last 1 y hy i value h) hvis hlatest
  exact (e.observe_allocated 0 (BitVec.ofNat 64 (p.counter+i.val)) ⟨0,i.val⟩
    (pre_cell_layout p initial pre larger extension .counter i.val i.isLt)).trans hv


#print axioms consistent_ticket_pair
#print axioms counter_co_all_bytes
#print axioms consistent_counter_order
#print axioms cell_observer_read
#print axioms consistent_counter_final
end SimpleMegakernel.Unified.NativeFrame
