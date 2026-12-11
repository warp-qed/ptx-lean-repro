import Kernels.SimpleMegakernel.NativeGraphFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

/-- Recover actual counter inputs and their coherence order from the unchanged
conditional memory laws on the real expanded graph. -/
theorem consistent_thread_pointers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (answers : d.matchesLaunchAndQueries p (e.execution.oracle (coord t))) :
    d.a=BitVec.ofNat 64 p.counter ∧ d.b=BitVec.ofNat 64 p.x ∧ d.c=BitVec.ofNat 64 p.y := by
  exact ⟨by simpa [parameterPointer] using answers.1,
    by simpa [parameterPointer] using answers.2.1,
    by simpa [parameterPointer] using answers.2.2.1⟩

theorem consistent_thread_accesses (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.matchesLaunchAndQueries p (e.execution.oracle (coord t))) :
    d.read=cellAccess p .counter d.ticket (pre.noWrap .counter) ∧
    d.write=cellAccess p .counter (d.ticket+1) (pre.noWrap .counter) ∧
    (match d.outcome with
      | .x access=>access=cellAccess p .x 1 (pre.noWrap .x)
      | .y access=>access=cellAccess p .y 2 (pre.noWrap .y)
      | .noJob=>True) := by
  obtain ⟨ha,hb,hc⟩:=consistent_thread_pointers p profile initial pre larger extension e consistent complete t d answers
  obtain ⟨hread,hwrite,hjob⟩:=valid
  rw [ha] at hread hwrite
  refine ⟨Except.ok.inj (hread.symm.trans (cell_access_valid p initial pre .counter t d.ticket)),
    Except.ok.inj (hwrite.symm.trans (cell_access_valid p initial pre .counter t (d.ticket+1))),?_⟩
  cases ho : d.outcome with
  | x access=>
    rw [ho] at hjob
    change access=cellAccess p .x 1 (pre.noWrap .x)
    rw [hb] at hjob
    exact Except.ok.inj (hjob.2.symm.trans (cell_access_valid p initial pre .x t 1))
  | y access=>
    rw [ho] at hjob
    change access=cellAccess p .y 2 (pre.noWrap .y)
    rw [hc] at hjob
    exact Except.ok.inj (hjob.2.symm.trans (cell_access_valid p initial pre .y t 2))
  | noJob=>trivial

theorem complete_counter_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (t : Tid) :
    ∃ (ticket : Word) (id : Nat),e.execution.oracle (coord t) 0=.scalar (.bits 32 ticket) ∧
      (e.toGraph rf co sc).event? id=some (counterEvent p initial pre t ticket) ∧
      (∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.reads id ⟨0,i.val⟩ (integerBytes 4 ticket i)) ∧
      (∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨0,i.val⟩ (integerBytes 4 (ticket+1) i)) := by
  obtain ⟨d,hd,ha,hfinal⟩ := complete_data p profile initial pre larger extension e complete t
  obtain ⟨hr,hw,_⟩:=consistent_thread_accesses p profile initial pre larger extension e consistent complete t d hd ha
  have hmem : counterEvent p initial pre t d.ticket ∈ e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [hfinal,final_events]
    unfold counterEvent
    rw [←hr,←hw]
    simp [ThreadData.events]
  have hevent:=raw_event_in_observed p profile initial pre larger extension e _ ((e.execution.event_mem _).mpr ⟨coord t,hmem⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hevent
  refine ⟨d.ticket,id,ha.2.2.2,hid,?_,?_⟩
  · intro i
    refine ⟨atomicOperation t (cellAccess p .counter d.ticket (pre.noWrap .counter))
      (cellAccess p .counter (d.ticket+1) (pre.noWrap .counter)),?_,
      cellAccess p .counter d.ticket (pre.noWrap .counter),rfl,
      (cellAccess p .counter d.ticket (pre.noWrap .counter)).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (cellAccess p .counter d.ticket (pre.noWrap .counter)) i,
      cell_byte_resolves p initial pre larger extension .counter d.ticket i⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid]
    rfl
  · intro i
    refine ⟨atomicOperation t (cellAccess p .counter d.ticket (pre.noWrap .counter))
      (cellAccess p .counter (d.ticket+1) (pre.noWrap .counter)),?_,
      cellAccess p .counter (d.ticket+1) (pre.noWrap .counter),rfl,
      (cellAccess p .counter (d.ticket+1) (pre.noWrap .counter)).footprint.byteAt i,
      MemoryAccess.atAddress_byteAt (cellAccess p .counter (d.ticket+1) (pre.noWrap .counter)) i,
      cell_byte_resolves p initial pre larger extension .counter (d.ticket+1) i⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid]
    rfl

theorem consistent_counter_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (i : Fin 4) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id ⟨0,i.val⟩ value) :
    ∃ (t : Tid) (d : ThreadData),d.valid p t ∧ d.matchesLaunchAndQueries p (e.execution.oracle (coord t)) ∧
      e.execution.finalState (coord t)=d.final t ∧
      (e.toGraph rf co sc).event? id=some (counterEvent p initial pre t d.ticket) ∧
      value=integerBytes 4 (d.ticket+1) i := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical larger.layout ⟨0,i.val⟩ value at hphysical
  rcases complete_event_memory_cases p profile initial pre larger extension e complete rf co sc id op hm with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases hw
  · obtain ⟨hread,hwrite,hjob⟩:=consistent_thread_accesses p profile initial pre larger extension e consistent complete t d hd ha
    rcases hkind with ⟨rfl,he⟩ | ⟨job,ho,rfl,he⟩ | ⟨job,ho,rfl,he⟩
    · have heq:=Option.some.inj hw
      rw [←heq,hwrite] at hphysical
      obtain ⟨j,hbyte,hvalue⟩:=cell_physical_index p initial pre larger extension .counter (d.ticket+1) ⟨0,i.val⟩ value hphysical
      have hij : j=i := Fin.ext (congrArg PhysicalByte.offset hbyte).symm
      subst j
      rw [hread,hwrite] at he
      exact ⟨t,d,hd,ha,hf,he,hvalue⟩
    · have heq:=Option.some.inj hw
      rw [←heq] at hphysical
      rw [ho] at hjob
      rw [hjob] at hphysical
      obtain ⟨j,hbyte,_⟩:=cell_physical_index p initial pre larger extension .x 1 ⟨0,i.val⟩ value hphysical
      have hbad : (0 : Nat)=1 := congrArg PhysicalByte.allocation hbyte
      cases hbad
    · have heq:=Option.some.inj hw
      rw [←heq] at hphysical
      rw [ho] at hjob
      rw [hjob] at hphysical
      obtain ⟨j,hbyte,_⟩:=cell_physical_index p initial pre larger extension .y 2 ⟨0,i.val⟩ value hphysical
      have hbad : (0 : Nat)=2 := congrArg PhysicalByte.allocation hbyte
      cases hbad
  · cases hw

theorem consistent_counter_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (t : Tid) (ticket : Word) (id : Nat)
    (he : (e.toGraph rf co sc).event? id=some (counterEvent p initial pre t ticket)) (i : Fin 4) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨0,i.val⟩ := by
  rintro (⟨write,value,hw,hrace,_⟩ | ⟨write,last,value,lastValue,hw,hl,hrace,_⟩)
  · obtain ⟨tw,dw,_,_,_,hew,_⟩:=consistent_counter_write p profile initial pre larger extension e consistent complete rf co sc write i value hw
    obtain ⟨_,_,_,_,hnotstrong⟩:=hrace
    exact hnotstrong (counter_events_strong p initial pre _ t tw ticket dw.ticket id write he hew)
  · obtain ⟨tw,dw,_,_,_,hew,_⟩:=consistent_counter_write p profile initial pre larger extension e consistent complete rf co sc write i value hw
    obtain ⟨tl,dl,_,_,_,hel,_⟩:=consistent_counter_write p profile initial pre larger extension e consistent complete rf co sc last i lastValue hl
    obtain ⟨_,_,_,_,hnotstrong⟩:=hrace
    exact hnotstrong (counter_events_strong p initial pre _ tw tl dw.ticket dl.ticket write last hew hel)

theorem counter_write_value (p : Params) (initial : InitialMemory) (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (g : ExecutionGraph SymbolicByte) (layout : g.layoutAt=fun _=>larger.layout)
    (t : Tid) (ticket : Word) (id : Nat) (he : g.event? id=some (counterEvent p initial pre t ticket))
    (i : Fin 4) (value : SymbolicByte) (h : g.toByteGraph.writes id ⟨0,i.val⟩ value) :
    value=integerBytes 4 (ticket+1) i := by
  let op:=atomicOperation t (cellAccess p .counter ticket (pre.noWrap .counter))
    (cellAccess p .counter (ticket+1) (pre.noWrap .counter))
  have hm : g.memory? id=some op := by
    simp [ExecutionGraph.memory?,he,counterEvent,atomicEvent,Event.memory?,op]
  obtain ⟨actual,ha,access,hw,hphysical⟩:=h
  change g.memory? id=some actual at ha
  have heq:=Option.some.inj (ha.symm.trans hm)
  subst actual
  have heq:=Option.some.inj hw
  subst access
  change (cellAccess p .counter (ticket+1) (pre.noWrap .counter)).atPhysical (g.layoutAt id) ⟨0,i.val⟩ value at hphysical
  rw [layout] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=cell_physical_index p initial pre larger extension .counter (ticket+1) ⟨0,i.val⟩ value hphysical
  have hij : j=i := Fin.ext (congrArg PhysicalByte.offset hbyte).symm
  subst j
  exact hvalue

theorem counter_source_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (tx ty : Tid) (vx vy : Word) (x y : Nat) (hne : tx≠ty)
    (hx : (w.graph e).event? x=some (counterEvent p initial pre tx vx))
    (hy : (w.graph e).event? y=some (counterEvent p initial pre ty vy))
    (i : Fin 4) (source : WriteSource) (hs : (w.graph e).toByteGraph.sourceExists ⟨0,i.val⟩ source) :
    source=.initial ∨ source=.event x ∨ source=.event y := by
  cases source with
  | initial=>exact Or.inl rfl
  | event id=>
    obtain ⟨value,hwrite⟩:=hs
    change (w.graph e).toByteGraph.writes id ⟨0,i.val⟩ value at hwrite
    obtain ⟨t,d,hd,ha,hf,he,_⟩:=consistent_counter_write p profile initial pre larger extension e consistent complete w.rf w.co w.sc
      id i value hwrite
    have ht : t=tx ∨ t=ty := by
      fin_cases t <;> fin_cases tx <;> fin_cases ty <;> simp_all
    rcases ht with rfl | rfl
    · exact Or.inr (Or.inl (congrArg WriteSource.event
        (counter_event_same_thread_id p initial pre _ hw.programPoints t d.ticket vx id x he hx)))
    · exact Or.inr (Or.inr (congrArg WriteSource.event
        (counter_event_same_thread_id p initial pre _ hw.programPoints t d.ticket vy id y he hy)))

theorem tickets_of_co (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (tx ty : Tid) (vx vy : Word) (x y : Nat) (hne : tx≠ty)
    (hx : (w.graph e).event? x=some (counterEvent p initial pre tx vx))
    (hy : (w.graph e).event? y=some (counterEvent p initial pre ty vy))
    (rx : ∀ i : Fin 4,(w.graph e).toByteGraph.reads x ⟨0,i.val⟩ (integerBytes 4 vx i))
    (ry : ∀ i : Fin 4,(w.graph e).toByteGraph.reads y ⟨0,i.val⟩ (integerBytes 4 vy i))
    (wx : ∀ i : Fin 4,(w.graph e).toByteGraph.writes x ⟨0,i.val⟩ (integerBytes 4 (vx+1) i))
    (wy : ∀ i : Fin 4,(w.graph e).toByteGraph.writes y ⟨0,i.val⟩ (integerBytes 4 (vy+1) i))
    (co : (w.graph e).co ⟨0,0⟩ (.event x) (.event y)) : vx=0 ∧ vy=1 := by
  let g:=w.graph e
  have hnomixed:=complete_no_mixed_size_race p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  have sxx:=counter_events_strong p initial pre g tx tx vx vx x x hx hx
  have syy:=counter_events_strong p initial pre g ty ty vy vy y y hy hy
  have sxy:=counter_events_strong p initial pre g tx ty vx vy x y hx hy
  have syx:=counter_events_strong p initial pre g ty tx vy vx y x hy hx
  have noSelfX:=ByteGraph.rmw_cannot_read_own_write g.toByteGraph g.po laws.scPerLocation x sxx
  have noSelfY:=ByteGraph.rmw_cannot_read_own_write g.toByteGraph g.po laws.scPerLocation y syy
  have noBack : ∀ i : Fin 4,¬g.rf ⟨0,i.val⟩ (.event y) x := by
    intro i hrf
    exact ByteGraph.strong_communication_two_cycle_forbidden g.toByteGraph g.po laws.scPerLocation x y sxy syx
      ⟨⟨0,0⟩,Or.inr (Or.inl co)⟩ ⟨⟨0,i.val⟩,Or.inl hrf⟩
  have hxzero : vx=0 := by
    apply integerBytes_injective 4
    intro i
    have hu:=consistent_counter_untainted p profile initial pre larger extension e consistent complete w.rf w.co w.sc (w.cause e) tx vx x hx i
    obtain ⟨source,hs,hrf,_⟩:=laws.sources x ⟨0,i.val⟩ ⟨_,rx i⟩ hu
    rcases counter_source_cases p profile initial pre larger extension e consistent complete w hw tx ty vx vy x y hne hx hy i source hs with
      rfl | rfl | rfl
    · have hv:=laws.values x ⟨0,i.val⟩ .initial (integerBytes 4 vx i) (rx i) hu hrf
      exact hv.symm.trans (pre.counterZero i)
    · exact False.elim (noSelfX ⟨0,i.val⟩ hrf)
    · exact False.elim (noBack i hrf)
  have noInitialY : ∀ i : Fin 4,¬g.rf ⟨0,i.val⟩ .initial y := by
    intro i
    exact laws.rmw y x ⟨0,0⟩ ⟨0,i.val⟩ .initial
      (counter_event_rmw p initial pre g ty vy y hy) syx ⟨_,wy 0⟩ ⟨_,wx 0⟩ co ⟨_,wx i⟩
      (laws.coherenceStructure.2.2.2 ⟨0,i.val⟩ x (integerBytes 4 (vx+1) i) (wx i))
  have hyone : vy=1 := by
    apply integerBytes_injective 4
    intro i
    have hu:=consistent_counter_untainted p profile initial pre larger extension e consistent complete w.rf w.co w.sc (w.cause e) ty vy y hy i
    obtain ⟨source,hs,hrf,_⟩:=laws.sources y ⟨0,i.val⟩ ⟨_,ry i⟩ hu
    rcases counter_source_cases p profile initial pre larger extension e consistent complete w hw tx ty vx vy x y hne hx hy i source hs with
      rfl | rfl | rfl
    · exact False.elim (noInitialY i hrf)
    · have hv:=laws.values y ⟨0,i.val⟩ (.event x) (integerBytes 4 vy i) (ry i) hu hrf
      have hv:=counter_write_value p initial pre larger extension g rfl tx vx x hx i (integerBytes 4 vy i) hv
      rw [hxzero] at hv
      exact hv
    · exact False.elim (noSelfY ⟨0,i.val⟩ hrf)
  exact ⟨hxzero,hyone⟩


#print axioms complete_counter_event
#print axioms consistent_counter_untainted
#print axioms counter_source_cases
#print axioms tickets_of_co
end SimpleMegakernel.Unified.NativeFrame
