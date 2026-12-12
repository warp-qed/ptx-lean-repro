import Kernels.Elementwise.NativeInputCorrectnessFrameProof

namespace Elementwise.NativeFrame
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem extended_pre_buffer_layout (p : Params) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (buffer : Buffer) (delta : Nat) (inside : delta<4*p.n.toNat) :
    larger.layout ⟨.global p.launch.device,BitVec.ofNat 64 ((p.pointer buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ :=
  extension.layout _ _ (pre_buffer_layout p initial xs alpha beta pre buffer delta inside)

theorem consistent_thread_active_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ (d : ThreadData) (x : ℝ) (read write : MemoryAccess SymbolicByte),
      d.valid (initial:=initial) p thread ∧ d.launchAndQueries (initial:=initial) p (e.execution.oracle thread) ∧
      e.execution.finalState thread=d.final p thread ∧ d.outcome=.active x read write := by
  obtain ⟨d,hd,ha,hfinal⟩:=complete_data p profile initial xs alpha beta pre larger extension e complete thread
  obtain ⟨_,_,hn,_,_⟩:=consistent_data_parameters p profile initial xs alpha beta pre larger extension e consistent complete thread d hd ha
  cases ho : d.outcome with
  | inactive=>
    have hv:=hd.2.2.2.2.2
    rw [ho] at hv
    rw [hn] at hv
    change decide (p.n.toNat≤(indexWord p thread).toNat)=true at hv
    have hle:=of_decide_eq_true hv
    have hword : (indexWord p thread).toNat=index p thread:=index_word_no_wrap p thread pre.indexNoWrap
    omega
  | active x read write=>exact ⟨d,x,read,write,hd,ha,hfinal,ho⟩

theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ id,(e.toGraph rf co sc).event? id=some (outputEvent p thread
      (bufferAccess p .y ⟨index p thread,hi⟩ (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨1,4*index p thread+j.val⟩
        (realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j) := by
  obtain ⟨d,x,read,write,hd,ha,hfinal,ho⟩ :=
    consistent_thread_active_data p profile initial xs alpha beta pre larger extension e consistent complete thread hi
  obtain ⟨hindex,hread,hwrite⟩:=consistent_active_accesses p profile initial xs alpha beta pre larger extension e consistent complete
    thread d hd ha x read write ho
  obtain ⟨hindex2,hinput⟩:=consistent_input_value p profile initial xs alpha beta pre larger extension e consistent complete
    thread d hd ha hfinal x read write ho
  have hcanonical : write=bufferAccess p .y ⟨index p thread,hi⟩
      (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y) := by
    simpa only [hinput] using hwrite
  have ht : outputEvent p thread write ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,final_events p thread d hd]
    simp [ThreadData.events,ho]
  rw [hcanonical] at ht
  have he:=raw_event_in_observed p profile initial xs alpha beta pre larger extension e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  let access:=bufferAccess p .y ⟨index p thread,hi⟩
    (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y)
  refine ⟨outputOperation p thread access,?_,access,rfl,
    access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
    extended_buffer_byte_resolves p initial xs alpha beta pre larger extension .y ⟨index p thread,hi⟩
      (alpha*xs ⟨index p thread,hi⟩+beta) j⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid];rfl

theorem consistent_output_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4) (id : Nat)
    (hid : (w.graph e).event? id=some (outputEvent p thread
      (bufferAccess p .y ⟨index p thread,hi⟩ (alpha*xs ⟨index p thread,hi⟩+beta) (pre.noWrap .y))))
    (other : Nat) (value : SymbolicByte)
    (hwrite : (w.graph e).toByteGraph.writes other ⟨1,4*index p thread+j.val⟩ value) :
    other=id ∧ value=realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j := by
  obtain ⟨actual,d,x,read,write,hd,ha,ho,hfinal,hevent,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial xs alpha beta pre larger extension e complete w.rf w.co w.sc
      other ⟨1,4*index p thread+j.val⟩ value hwrite
  obtain ⟨hindex,hread,houtput⟩:=consistent_active_accesses p profile initial xs alpha beta pre larger extension e consistent complete
    actual d hd ha x read write ho
  obtain ⟨hindex2,hinput⟩:=consistent_input_value p profile initial xs alpha beta pre larger extension e consistent complete
    actual d hd ha hfinal x read write ho
  rw [houtput] at hphysical
  obtain ⟨k,hbyte,hvalue⟩:=buffer_physical p initial xs alpha beta pre larger extension .y
    ⟨index p actual,hindex⟩ (alpha*x+beta) ⟨1,4*index p thread+j.val⟩ value hphysical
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
  · apply hw.programPoints other id ⟨(geometry p).threadId thread,17,0,0⟩
    · change (w.graph e).programPoint other=_
      simp [ConsistencyWitness.graph,ExecutionGraph.programPoint,hevent,outputEvent,
        Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hid,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · simpa only [hinput] using hvalue
#print axioms consistent_output_event
#print axioms consistent_output_write_unique


theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨1,4*index p thread+j.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨1,4*index p thread+j.val⟩
        (e.observed ⟨1,4*index p thread+j.val⟩) := by
  have hlayout:=extended_pre_buffer_layout p initial xs alpha beta pre larger extension .y (4*index p thread+j.val)
    (by have hj:=j.isLt;omega)
  have hcover:=e.domain.covers p.launch.device
    (BitVec.ofNat 64 (p.y.toNat+(4*index p thread+j.val))) ⟨1,4*index p thread+j.val⟩ hlayout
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
  · change access.atPhysical larger.layout ⟨1,4*index p thread+j.val⟩ (e.observed ⟨1,4*index p thread+j.val⟩)
    change access.atPhysical larger.layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead

theorem consistent_output_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) (j : Fin 4) :
    e.observe ⟨1,4*index p thread+j.val⟩=
      realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial xs alpha beta pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  let byte : PhysicalByte:=⟨1,4*index p thread+j.val⟩
  let value:=realBytes .f32 (alpha*xs ⟨index p thread,hi⟩+beta) j
  obtain ⟨write,hwriteEvent,hwriteBytes⟩ :=
    consistent_output_event p profile initial xs alpha beta pre larger extension e consistent complete w.rf w.co w.sc thread hi
  have hwrite : (w.graph e).toByteGraph.writes write byte value:=hwriteBytes j
  have hunique:=consistent_output_write_unique p profile initial xs alpha beta pre larger extension e consistent complete
    w hw thread hi j write hwriteEvent
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩ :=
    output_observer_read p profile initial xs alpha beta pre larger extension e w.rf w.co w.sc thread hi j
  have hfree:=observer_operation_no_race p profile initial xs alpha beta pre larger extension e complete w.rf w.co w.sc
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
    have hv:=write_cause_to_observer p profile initial xs alpha beta pre larger extension e complete w.rf w.co w.sc
      w.barriers w.mbarriers read write site hs hreadEvent value hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers
      ⟨1,4*index p thread+j.val⟩ write read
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
  have hlayout:=extended_pre_buffer_layout p initial xs alpha beta pre larger extension .y (4*index p thread+j.val)
    (by have hj:=j.isLt;omega)
  exact (e.observe_allocated p.launch.device
    (BitVec.ofNat 64 (p.y.toNat+(4*index p thread+j.val))) byte hlayout).trans hv

theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) : Post p xs alpha beta e.observe := by
  intro i j
  have hblock : 0<p.block:=pre.geometry.2.2.2.1
  let thread:=outputThread p hblock pre.coverage i
  have hindex : index p thread=i.val := output_thread_index p hblock pre.coverage i
  have hi : index p thread<p.n.toNat := by rw [hindex];exact i.isLt
  have hvalue:=consistent_output_bytes p profile initial xs alpha beta pre larger extension e consistent complete thread hi j
  have hfin : (⟨index p thread,hi⟩ : Fin p.n.toNat)=i:=Fin.ext hindex
  rw [hfin] at hvalue
  simpa only [hindex] using hvalue
#print axioms output_observer_read
#print axioms consistent_output_bytes
#print axioms universal_correctness


end Elementwise.NativeFrame
