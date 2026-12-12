import Kernels.MoERouting.NativeInputValueFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem consistent_thread_active_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ (d : ThreadData) (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte),
      d.valid p thread ∧ d.launchAndQueries p (e.execution.oracle thread) ∧
      e.execution.finalState thread=d.final p thread ∧ d.outcome=.active left right read0 read1 write := by
  obtain ⟨d,hd,ha,hfinal⟩:=complete_data p profile initial score0 score1 pre larger extension e complete thread
  obtain ⟨_,_,_,hn⟩:=consistent_data_parameters p profile initial score0 score1 pre larger extension e consistent complete thread d hd ha
  cases ho : d.outcome with
  | inactive=>
    have hv:=hd.2.2.2.2
    rw [ho] at hv
    rw [hn] at hv
    change decide (p.n.toNat≤(indexWord p thread).toNat)=true at hv
    have hle:=of_decide_eq_true hv
    have hword : (indexWord p thread).toNat=index p thread:=index_word_no_wrap p thread pre.indexNoWrap
    omega
  | active left right read0 read1 write=>exact ⟨d,left,right,read0,read1,write,hd,ha,hfinal,ho⟩

theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ id,(e.toGraph rf co sc).event? id=some (outputEvent p thread
      (bufferAccess p .route ⟨index p thread,hi⟩
        (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route))) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨2,4*index p thread+j.val⟩
        (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩)) j) := by
  obtain ⟨d,left,right,read0,read1,write,hd,ha,hfinal,ho⟩ :=
    consistent_thread_active_data p profile initial score0 score1 pre larger extension e consistent complete thread hi
  obtain ⟨hindex,hread0,hread1,hwrite⟩:=consistent_active_accesses p profile initial score0 score1 pre larger extension e consistent complete
    thread d hd ha left right read0 read1 write ho
  obtain ⟨hindex2,hleft,hright⟩:=consistent_input_values p profile initial score0 score1 pre larger extension e consistent complete
    thread d hd ha hfinal left right read0 read1 write ho
  have canonical : write=bufferAccess p .route ⟨index p thread,hi⟩
      (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route) := by
    simpa only [hleft,hright] using hwrite
  have ht : outputEvent p thread write ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,final_events p thread d hd]
    simp [ThreadData.events,ho]
  rw [canonical] at ht
  have he:=raw_event_in_observed p profile initial score0 score1 pre larger extension e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  let access:=bufferAccess p .route ⟨index p thread,hi⟩
    (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route)
  refine ⟨outputOperation p thread access,?_,access,rfl,
    access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
    extended_buffer_byte_resolves p initial score0 score1 pre larger extension .route ⟨index p thread,hi⟩
      (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) j⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid];rfl

theorem consistent_output_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4) (id : Nat)
    (hid : (w.graph e).event? id=some (outputEvent p thread
      (bufferAccess p .route ⟨index p thread,hi⟩
        (integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩))) (pre.noWrap .route))))
    (other : Nat) (value : SymbolicByte)
    (hwrite : (w.graph e).toByteGraph.writes other ⟨2,4*index p thread+j.val⟩ value) :
    other=id ∧ value=integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩)) j := by
  obtain ⟨actual,d,left,right,read0,read1,write,hd,ha,ho,hfinal,hevent,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial score0 score1 pre larger extension e complete w.rf w.co w.sc
      other ⟨2,4*index p thread+j.val⟩ value hwrite
  obtain ⟨hindex,hread0,hread1,houtput⟩:=consistent_active_accesses p profile initial score0 score1 pre larger extension e consistent complete
    actual d hd ha left right read0 read1 write ho
  obtain ⟨hindex2,hleft,hright⟩:=consistent_input_values p profile initial score0 score1 pre larger extension e consistent complete
    actual d hd ha hfinal left right read0 read1 write ho
  rw [houtput] at hphysical
  obtain ⟨k,hbyte,hvalue⟩:=buffer_physical p initial score0 score1 pre larger extension .route
    ⟨index p actual,hindex⟩ (integerBytes 4 (routeWord left right)) ⟨2,4*index p thread+j.val⟩ value hphysical
  have hoff:=congrArg PhysicalByte.offset hbyte
  have hactual : actual=thread := by
    apply index_injective p
    have hj:=j.isLt
    have hk:=k.isLt
    change 4*index p thread+j.val=4*index p actual+k.val at hoff
    omega
  subst actual
  have hkj : k=j := by
    apply Fin.ext
    change 4*index p thread+j.val=4*index p thread+k.val at hoff
    omega
  subst k
  constructor
  · apply hw.programPoints other id ⟨(geometry p).threadId thread,19,0,0⟩
    · change (w.graph e).programPoint other=_
      simp [ConsistencyWitness.graph,ExecutionGraph.programPoint,hevent,outputEvent,
        Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hid,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · simpa only [hleft,hright] using hvalue

#print axioms consistent_thread_active_data
#print axioms consistent_output_event
#print axioms consistent_output_write_unique
theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨2,4*index p thread+j.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨2,4*index p thread+j.val⟩
        (e.observed ⟨2,4*index p thread+j.val⟩) := by
  have hlayout:=extended_pre_buffer_layout p initial score0 score1 pre larger extension .route (4*index p thread+j.val)
    (by have hj:=j.isLt;omega)
  have hcover:=e.domain.covers p.launch.device
    (BitVec.ofNat 64 (p.route.toNat+(4*index p thread+j.val))) ⟨2,4*index p thread+j.val⟩ hlayout
  obtain ⟨site,hs,hphysical⟩:=List.mem_map.mp hcover
  have hmem : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.observerEvents :=
    List.mem_map.mpr ⟨site,hs,rfl⟩
  have hglobal : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.events :=
    List.mem_append_right _ hmem
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hglobal
  refine ⟨site,hs,hphysical,id,hid,?_⟩
  obtain ⟨op,access,hm,hr,hphysicalRead⟩:=e.observer_reads_site site hs
  refine ⟨op,?_,access,hr,?_⟩
  · change e.events[id]?.bind Event.memory?=some op
    rw [hid];exact hm
  · change access.atPhysical larger.layout ⟨2,4*index p thread+j.val⟩ (e.observed ⟨2,4*index p thread+j.val⟩)
    change access.atPhysical larger.layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead

theorem consistent_output_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4) :
    e.observe ⟨2,4*index p thread+j.val⟩=
      integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩)) j := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial score0 score1 pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  let byte : PhysicalByte:=⟨2,4*index p thread+j.val⟩
  let value:=integerBytes 4 (routeWord (score0 ⟨index p thread,hi⟩) (score1 ⟨index p thread,hi⟩)) j
  obtain ⟨write,hwriteEvent,hwriteBytes⟩ :=
    consistent_output_event p profile initial score0 score1 pre larger extension e consistent complete w.rf w.co w.sc thread hi
  have hwrite : (w.graph e).toByteGraph.writes write byte value:=hwriteBytes j
  have hunique:=consistent_output_write_unique p profile initial score0 score1 pre larger extension e consistent complete
    w hw thread hi j write hwriteEvent
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩ :=
    output_observer_read p profile initial score0 score1 pre larger extension e w.rf w.co w.sc thread hi j
  have hfree:=observer_operation_no_race p profile initial score0 score1 pre larger extension e complete w.rf w.co w.sc
    w.barriers w.mbarriers read site hs hreadEvent
  have huntainted : ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte := by
    rintro (⟨other,written,_,hrace,_⟩ | ⟨other,last,written,lastValue,ho,hl,hrace,_⟩)
    · exact (hfree other).1 hrace
    · have heq : other=last :=
        (hunique other written ho).1.trans (hunique last lastValue hl).1.symm
      obtain ⟨_,hconflict,_,_,_⟩:=hrace
      exact hconflict.1 heq
  have hvis : (w.cause e) byte write read := by
    have hws : (w.graph e).toByteGraph.writes write site.physical value := by
      simpa only [hphysical] using hwrite
    have hv:=write_cause_to_observer p profile initial score0 score1 pre larger extension e complete w.rf w.co w.sc
      w.barriers w.mbarriers read write site hs hreadEvent value hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers
      ⟨2,4*index p thread+j.val⟩ write read
    simpa only [hphysical] using hv
  have hlatest : ∀ source,(w.graph e).toByteGraph.sourceExists byte source →
      source=.event write ∨ (w.graph e).toByteGraph.co byte source (.event write) := by
    intro source hsource
    cases source with
    | initial=>exact Or.inr (laws.coherenceStructure.2.2.2 byte write value hwrite)
    | event other=>
      obtain ⟨written,hwritten⟩:=hsource
      exact Or.inl (congrArg WriteSource.event (hunique other written hwritten).1)
  have hv:=ByteGraph.observer_value_of_latest (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read write byte (e.observed byte) value
    hread huntainted hwrite (fun written h=>(hunique write written h).2) hvis hlatest
  have hlayout:=extended_pre_buffer_layout p initial score0 score1 pre larger extension .route (4*index p thread+j.val)
    (by have hj:=j.isLt;omega)
  exact (e.observe_allocated p.launch.device
    (BitVec.ofNat 64 (p.route.toNat+(4*index p thread+j.val))) byte hlayout).trans hv

theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) : Post p score0 score1 e.observe := by
  intro i j
  have hblock : 0<p.block:=pre.geometry.2.2.2.1
  let thread:=outputThread p hblock pre.coverage i
  have hindex : index p thread=i.val := output_thread_index p hblock pre.coverage i
  have hi : index p thread<p.n.toNat := by rw [hindex];exact i.isLt
  have hvalue:=consistent_output_bytes p profile initial score0 score1 pre larger extension e consistent complete thread hi j
  have hfin : (⟨index p thread,hi⟩ : Fin p.n.toNat)=i:=Fin.ext hindex
  rw [hfin] at hvalue
  simpa only [hindex] using hvalue
#print axioms output_observer_read
#print axioms consistent_output_bytes
#print axioms universal_correctness


end MoERouting.NativeFrame
