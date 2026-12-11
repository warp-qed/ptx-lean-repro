import Kernels.SimpleMegakernel.NativeCounterOrderFrameProof
namespace SimpleMegakernel.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

theorem consistent_equal_ticket_thread (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (t u : Tid) (ticket : Word)
    (ht : e.execution.oracle (coord t) 0=.scalar (.bits 32 ticket))
    (hu : e.execution.oracle (coord u) 0=.scalar (.bits 32 ticket)) : t=u := by
  rcases consistent_ticket_pair p profile initial pre larger extension e consistent complete with ⟨h0,h1⟩ | ⟨h0,h1⟩
  all_goals fin_cases t <;> fin_cases u <;>
    simp_all [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq]
  all_goals
    have hbad:=congrArg BitVec.toNat (ht.trans hu.symm)
    norm_num at hbad

theorem consistent_job_ticket_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) :
    ∃ t : Tid,e.execution.oracle (coord t) 0=.scalar (.bits 32 (jobTicket cell)) := by
  rcases consistent_ticket_pair p profile initial pre larger extension e consistent complete with ⟨h0,h1⟩ | ⟨h0,h1⟩
  · rcases hc with rfl | rfl
    · exact ⟨0,h0⟩
    · exact ⟨1,h1⟩
  · rcases hc with rfl | rfl
    · exact ⟨1,h1⟩
    · exact ⟨0,h0⟩

theorem consistent_job_outcome (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (t : Tid) (d : ThreadData) (hd : d.valid p t)
    (ha : d.matchesLaunchAndQueries p (e.execution.oracle (coord t))) (cell : Cell) (hc : cell=.x ∨ cell=.y)
    (ticket : d.ticket=jobTicket cell) :
    d.outcome=jobOutcome cell (cellAccess p cell (jobValue cell) (pre.noWrap cell)) := by
  have haccess:=consistent_thread_accesses p profile initial pre larger extension e consistent complete t d hd ha
  have hvalid:=hd.2.2
  rcases hc with rfl | rfl
  · change d.ticket=0 at ticket
    cases ho : d.outcome with
    | x access=>
      rw [ho] at haccess
      change JobOutcome.x access=JobOutcome.x (cellAccess p .x 1 (pre.noWrap .x))
      exact congrArg JobOutcome.x haccess.2.2
    | y access=>
      rw [ho] at hvalid
      have bad : (0 : Word)=1 := ticket.symm.trans hvalid.1
      exact False.elim ((by decide : (0 : Word)≠1) bad)
    | noJob=>
      rw [ho] at hvalid
      exact False.elim (hvalid.1 ticket)
  · change d.ticket=1 at ticket
    cases ho : d.outcome with
    | x access=>
      rw [ho] at hvalid
      have bad : (1 : Word)=0 := ticket.symm.trans hvalid.1
      exact False.elim ((by decide : (1 : Word)≠0) bad)
    | y access=>
      rw [ho] at haccess
      change JobOutcome.y access=JobOutcome.y (cellAccess p .y 2 (pre.noWrap .y))
      exact congrArg JobOutcome.y haccess.2.2
    | noJob=>
      rw [ho] at hvalid
      exact False.elim (hvalid.2 ticket)

theorem consistent_job_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) :
    ∃ (t : Tid) (id : Nat),e.execution.oracle (coord t) 0=.scalar (.bits 32 (jobTicket cell)) ∧
      (e.toGraph rf co sc).event? id=some (storeEvent t (jobIndex cell)
        (cellAccess p cell (jobValue cell) (pre.noWrap cell))) ∧
      ∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨allocation cell,i.val⟩ (integerBytes 4 (jobValue cell) i) := by
  obtain ⟨t,ht⟩:=consistent_job_ticket_exists p profile initial pre larger extension e consistent complete cell hc
  obtain ⟨d,hd,ha,hfinal⟩:=complete_data p profile initial pre larger extension e complete t
  have ticket : d.ticket=jobTicket cell := by
    simpa [OracleValue.scalar.injEq,Scalar.bits.injEq,heq_eq_eq] using ha.2.2.2.symm.trans ht
  have outcome:=consistent_job_outcome p profile initial pre larger extension e consistent complete t d hd ha cell hc ticket
  have hmem : storeEvent t (jobIndex cell) (cellAccess p cell (jobValue cell) (pre.noWrap cell)) ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [hfinal,final_events]
    rcases hc with rfl | rfl <;> simp [ThreadData.events,outcome,jobOutcome,jobIndex]
  have hevent:=raw_event_in_observed p profile initial pre larger extension e _ ((e.execution.event_mem _).mpr ⟨coord t,hmem⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hevent
  refine ⟨t,id,ht,hid,?_⟩
  intro i
  refine ⟨storeOperation t (cellAccess p cell (jobValue cell) (pre.noWrap cell)),?_,
    cellAccess p cell (jobValue cell) (pre.noWrap cell),rfl,
    (cellAccess p cell (jobValue cell) (pre.noWrap cell)).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (cellAccess p cell (jobValue cell) (pre.noWrap cell)) i,cell_byte_resolves p initial pre larger extension cell (jobValue cell) i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl

theorem consistent_job_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) (id : Nat) (i : Fin 4) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id ⟨allocation cell,i.val⟩ value) :
    ∃ t : Tid,e.execution.oracle (coord t) 0=.scalar (.bits 32 (jobTicket cell)) ∧
      (e.toGraph rf co sc).event? id=some (storeEvent t (jobIndex cell)
        (cellAccess p cell (jobValue cell) (pre.noWrap cell))) ∧
      value=integerBytes 4 (jobValue cell) i := by
  obtain ⟨op,hm,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hm
  change access.atPhysical larger.layout ⟨allocation cell,i.val⟩ value at hphysical
  rcases complete_event_memory_cases p profile initial pre larger extension e complete rf co sc id op hm with
    ⟨t,slot,v,rfl⟩ | ⟨t,d,hd,ha,hf,hkind⟩ | ⟨site,hs,rfl,_⟩
  · cases hw
  · obtain ⟨hread,hwrite,hjob⟩:=consistent_thread_accesses p profile initial pre larger extension e consistent complete t d hd ha
    rcases hkind with ⟨rfl,he⟩ | ⟨job,ho,rfl,he⟩ | ⟨job,ho,rfl,he⟩
    · have heq:=Option.some.inj hw
      rw [←heq,hwrite] at hphysical
      obtain ⟨j,hbyte,_⟩:=cell_physical_index p initial pre larger extension .counter (d.ticket+1) _ value hphysical
      have bad:=congrArg PhysicalByte.allocation hbyte
      rcases hc with rfl | rfl <;> simp [allocation] at bad
    · have heq:=Option.some.inj hw
      rw [←heq] at hphysical
      rw [ho] at hjob
      rw [hjob] at hphysical he
      obtain ⟨j,hbyte,hvalue⟩:=cell_physical_index p initial pre larger extension .x 1 _ value hphysical
      have hcell : cell=.x := allocation_injective (congrArg PhysicalByte.allocation hbyte)
      subst cell
      have hij : j=i := Fin.ext (congrArg PhysicalByte.offset hbyte).symm
      subst j
      have hvalid:=hd.2.2
      rw [ho] at hvalid
      refine ⟨t,?_,he,hvalue⟩
      change e.execution.oracle (coord t) 0=.scalar (.bits 32 (0 : Word))
      rw [←hvalid.1]
      exact ha.2.2.2
    · have heq:=Option.some.inj hw
      rw [←heq] at hphysical
      rw [ho] at hjob
      rw [hjob] at hphysical he
      obtain ⟨j,hbyte,hvalue⟩:=cell_physical_index p initial pre larger extension .y 2 _ value hphysical
      have hcell : cell=.y := allocation_injective (congrArg PhysicalByte.allocation hbyte)
      subst cell
      have hij : j=i := Fin.ext (congrArg PhysicalByte.offset hbyte).symm
      subst j
      have hvalid:=hd.2.2
      rw [ho] at hvalid
      refine ⟨t,?_,he,hvalue⟩
      change e.execution.oracle (coord t) 0=.scalar (.bits 32 (1 : Word))
      rw [←hvalid.1]
      exact ha.2.2.2
  · cases hw

theorem consistent_job_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) (t : Tid) (write : Nat)
    (ticket : e.execution.oracle (coord t) 0=.scalar (.bits 32 (jobTicket cell)))
    (he : (w.graph e).event? write=some (storeEvent t (jobIndex cell)
      (cellAccess p cell (jobValue cell) (pre.noWrap cell))))
    (i : Fin 4) (other : Nat) (value : SymbolicByte)
    (h : (w.graph e).toByteGraph.writes other ⟨allocation cell,i.val⟩ value) :
    other=write ∧ value=integerBytes 4 (jobValue cell) i := by
  obtain ⟨u,hu,heo,hvalue⟩:=consistent_job_write p profile initial pre larger extension e consistent complete w.rf w.co w.sc cell hc other i value h
  change (w.graph e).event? other=some (storeEvent u (jobIndex cell)
    (cellAccess p cell (jobValue cell) (pre.noWrap cell))) at heo
  have hut:=consistent_equal_ticket_thread p profile initial pre larger extension e consistent complete u t (jobTicket cell) hu ticket
  subst u
  refine ⟨?_,hvalue⟩
  apply hw.programPoints other write ⟨thread t,jobIndex cell,0,0⟩
  · simp [ExecutionGraph.programPoint,heo,storeEvent,Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.programPoint,he,storeEvent,Event.programPoint,EventOrigin.programPoint]

theorem consistent_job_final (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete)
    (cell : Cell) (hc : cell=.x ∨ cell=.y) (i : Fin 4) :
    e.observe ⟨allocation cell,i.val⟩=integerBytes 4 (jobValue cell) i := by
  obtain ⟨w,hw⟩:=consistent.witness
  let g:=w.graph e
  have laws:=hw.enabled_memory_laws
    (complete_no_mixed_size_race p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers)
  obtain ⟨t,write,ticket,he,hbytes⟩:=consistent_job_event p profile initial pre larger extension e consistent complete w.rf w.co w.sc cell hc
  have unique:=consistent_job_write_unique p profile initial pre larger extension e consistent complete w hw cell hc t write ticket he i
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩:=cell_observer_read p profile initial pre larger extension e w.rf w.co w.sc cell i
  have hfree:=observer_operation_no_race p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers read site hs hreadEvent
  have huntainted : ¬g.toByteGraph.tainted g.po (w.cause e) read ⟨allocation cell,i.val⟩ := by
    rintro (⟨other,written,_,hrace,_⟩ | ⟨other,last,written,lastValue,ho,hl,hrace,_⟩)
    · exact (hfree other).1 hrace
    · have heq:other=last := (unique other written ho).1.trans (unique last lastValue hl).1.symm
      obtain ⟨_,hconflict,_,_,_⟩:=hrace
      exact hconflict.1 heq
  have hvis : (w.cause e) ⟨allocation cell,i.val⟩ write read := by
    have hws : g.toByteGraph.writes write site.physical (integerBytes 4 (jobValue cell) i) := by
      have hb : g.toByteGraph.writes write ⟨allocation cell,i.val⟩ (integerBytes 4 (jobValue cell) i) := hbytes i
      simpa only [hphysical] using hb
    have hv:=write_cause_to_observer p profile initial pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
      read write site hs hreadEvent _ hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers ⟨allocation cell,i.val⟩ write read
    simpa only [hphysical] using hv
  have hlatest : ∀ source,g.toByteGraph.sourceExists ⟨allocation cell,i.val⟩ source →
      source=.event write ∨ g.co ⟨allocation cell,i.val⟩ source (.event write) := by
    intro source hsource
    cases source with
    | initial=>exact Or.inr (laws.coherenceStructure.2.2.2 _ write _ (hbytes i))
    | event other=>
      obtain ⟨value,hwrite⟩:=hsource
      exact Or.inl (congrArg WriteSource.event (unique other value hwrite).1)
  have hv:=ByteGraph.observer_value_of_latest g.toByteGraph g.po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read write ⟨allocation cell,i.val⟩ (e.observed ⟨allocation cell,i.val⟩)
    (integerBytes 4 (jobValue cell) i) hread huntainted (hbytes i) (fun value h=>(unique write value h).2) hvis hlatest
  exact (e.observe_allocated 0 (BitVec.ofNat 64 (p.base cell+i.val)) ⟨allocation cell,i.val⟩
    (pre_cell_layout p initial pre larger extension cell i.val i.isLt)).trans hv

theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger) (e : ObservedExecution (extendedKernel p profile initial larger))
    (consistent : Consistent e) (complete : e.execution.Complete) : Post e.observe := by
  exact ⟨consistent_counter_final p profile initial pre larger extension e consistent complete,
    consistent_job_final p profile initial pre larger extension e consistent complete .x (Or.inl rfl),
    consistent_job_final p profile initial pre larger extension e consistent complete .y (Or.inr rfl)⟩


#print axioms consistent_equal_ticket_thread
#print axioms consistent_job_ticket_exists
#print axioms consistent_job_outcome
#print axioms consistent_job_event
#print axioms consistent_job_write
#print axioms consistent_job_write_unique
#print axioms consistent_job_final
#print axioms universal_correctness
end SimpleMegakernel.Unified.NativeFrame
