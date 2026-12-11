import Kernels.TwoThreadAdd.NativeGraphFrameProof
namespace TwoThreadAdd.Unified.NativeFrame
open PTX.Model
set_option maxHeartbeats 1000000

/-- Original successful source accesses retain exactly their physical payloads. -/
theorem buffer_physical_index (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (t : Tid) (word : Word) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (bufferAccess p buffer t word (pre.noWrap buffer)).atPhysical larger.layout byte value) :
    ∃ i : Fin 4,byte=⟨allocation buffer,4*t.val+i.val⟩ ∧ value=integerBytes 4 word i := by
  have actual := buffer_access_valid p initial a b pre buffer t word
  have old := (extension.memoryAccess_physical_iff (thread t) .global
    (BitVec.ofNat 64 (p.base buffer) + offset t) ⟨4,by decide,integerBytes 4 word⟩ 4
    (bufferAccess p buffer t word (pre.noWrap buffer)) actual byte value).mpr h
  exact TwoThreadAdd.Unified.buffer_physical_index p initial a b pre buffer t word byte value old

theorem buffer_byte_resolves (p : Params) (initial : InitialMemory) (a b : Tid → Word)
    (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (buffer : Buffer) (t : Tid) (word : Word) (i : Fin 4) :
    larger.layout ((bufferAccess p buffer t word (pre.noWrap buffer)).footprint.byteAt i) =
      some ⟨allocation buffer,4*t.val+i.val⟩ :=
  extension.layout _ _ (TwoThreadAdd.Unified.buffer_byte_resolves p initial a b pre buffer t word i)

theorem consistent_thread_pointers (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData)
    (answers : d.matchesLaunchAndQueries p (e.execution.oracle (coord t))) :
    d.a=BitVec.ofNat 64 p.a ∧ d.b=BitVec.ofNat 64 p.b ∧ d.c=BitVec.ofNat 64 p.c := by
  exact ⟨by simpa [parameterPointer] using answers.1,
    by simpa [parameterPointer] using answers.2.1,
    by simpa [parameterPointer] using answers.2.2.1⟩


theorem consistent_thread_accesses (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.matchesLaunchAndQueries p (e.execution.oracle (coord t))) :
    d.readA=bufferAccess p .a t d.left (pre.noWrap .a) ∧
    d.readB=bufferAccess p .b t d.right (pre.noWrap .b) ∧
    d.writeC=bufferAccess p .c t (d.left+d.right) (pre.noWrap .c) := by
  obtain ⟨ha,hb,hc⟩:=consistent_thread_pointers p profile initial a b pre larger extension e consistent complete t d answers
  obtain ⟨hA,hB,hC⟩:=valid
  rw [ha] at hA
  rw [hb] at hB
  rw [hc] at hC
  exact ⟨Except.ok.inj (hA.symm.trans (buffer_access_valid p initial a b pre .a t d.left)),
    Except.ok.inj (hB.symm.trans (buffer_access_valid p initial a b pre .b t d.right)),
    Except.ok.inj (hC.symm.trans (buffer_access_valid p initial a b pre .c t (d.left+d.right)))⟩


theorem complete_execution_event_normal_form (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete) :
    ∃ d : Tid → ThreadData,
      (∀ t,(d t).valid p t ∧ (d t).matchesLaunchAndQueries p (e.execution.oracle (coord t)) ∧
        e.execution.finalState (coord t)=(d t).final t) ∧
      e.execution.events=(d 0).events 0++(d 1).events 1 := by
  obtain ⟨d,hd,events⟩ := TwoThreadAdd.Unified.complete_execution_event_normal_form p profile initial
    (originalObserved p profile initial a b pre larger e)
    ((complete_iff p profile initial a b pre larger extension e.execution).mpr complete)
  refine ⟨d,?_,?_⟩
  · intro t
    exact ⟨(hd t).1,(hd t).2.1,
      (finalState_eq p profile initial a b pre larger extension e.execution (coord t)).symm.trans (hd t).2.2⟩
  · exact (program_events_eq p profile initial a b pre larger extension e.execution).symm.trans events

theorem complete_actual_write (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (t : Tid) (d : ThreadData),d.valid p t ∧ d.matchesLaunchAndQueries p (e.execution.oracle (coord t)) ∧
      (e.toGraph rf co sc).event? id=some (dataEvent t 12 .store none (some d.writeC)) ∧
      d.writeC.atPhysical larger.layout byte value := by
  obtain ⟨op,hop,access,hw,hphysical⟩:=h
  change (e.toGraph rf co sc).memory? id=some op at hop
  cases he : (e.toGraph rf co sc).event? id with
  | none => simp [ExecutionGraph.memory?,he] at hop
  | some event =>
    have hm : event.memory?=some op := by simpa [ExecutionGraph.memory?,he] using hop
    have hmem : event ∈ e.events := List.mem_of_getElem? he
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at hmem
    rcases hmem with ((hstart | hraw) | hend) | hobs
    · subst event;cases hm
    · obtain ⟨d,hd,hevents⟩:=complete_execution_event_normal_form p profile initial a b pre larger extension e complete
      rw [hevents,List.mem_append] at hraw
      rcases hraw with h0 | h1
      · obtain ⟨rfl,rfl⟩:=thread_store_only (d 0) 0 event op access h0 hm hw
        exact ⟨0,d 0,(hd 0).1,(hd 0).2.1,rfl,hphysical⟩
      · obtain ⟨rfl,rfl⟩:=thread_store_only (d 1) 1 event op access h1 hm hw
        exact ⟨1,d 1,(hd 1).1,(hd 1).2.1,rfl,hphysical⟩
    · subst event;cases hm
    · obtain ⟨site,_,rfl⟩:=List.mem_map.mp hobs
      cases hm
      cases hw


theorem consistent_write_output_only (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=2 := by
  obtain ⟨t,d,hd,ha,_,hphysical⟩:=complete_actual_write p profile initial a b pre larger extension e complete rf co sc id byte value h
  obtain ⟨_,_,hc⟩:=consistent_thread_accesses p profile initial a b pre larger extension e consistent complete t d hd ha
  rw [hc] at hphysical
  obtain ⟨i,heq,_⟩:=buffer_physical_index p initial a b pre larger extension .c t (d.left+d.right) byte value hphysical
  exact congrArg PhysicalByte.allocation heq


theorem consistent_untouched_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (id : Nat) (byte : PhysicalByte) (halloc : byte.allocation≠2) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id byte := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  all_goals exact halloc (consistent_write_output_only p profile initial a b pre larger extension e consistent complete rf co sc w byte v hw)


theorem consistent_initial_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte) (halloc : byte.allocation≠2)
    (hr : (w.graph e).toByteGraph.reads id byte value) : value=initial byte := by
  have hnomixed:=complete_no_mixed_size_race p profile initial a b pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id byte value hr
    (consistent_untouched_untainted p profile initial a b pre larger extension e consistent complete w.rf w.co w.sc (w.cause e) id byte halloc)
    (fun write written h=>halloc (consistent_write_output_only p profile initial a b pre larger extension e consistent complete
      w.rf w.co w.sc write byte written h))


theorem actual_buffer_read_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (t : Tid) (index : Nat) (buffer : Buffer) (word : Word)
    (hmem : dataEvent t index .load (some (bufferAccess p buffer t word (pre.noWrap buffer))) none ∈
      e.execution.threadEvents (coord t)) :
    ∃ id,∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.reads id
      ⟨allocation buffer,4*t.val+i.val⟩ (integerBytes 4 word i) := by
  have hevent:=raw_event_in_observed p profile initial a b pre larger extension e _ ((e.execution.event_mem _).mpr ⟨coord t,hmem⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hevent
  refine ⟨id,?_⟩
  intro i
  refine ⟨dataOperation t .load (some (bufferAccess p buffer t word (pre.noWrap buffer))) none,?_,
    bufferAccess p buffer t word (pre.noWrap buffer),rfl,
    (bufferAccess p buffer t word (pre.noWrap buffer)).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (bufferAccess p buffer t word (pre.noWrap buffer)) i,buffer_byte_resolves p initial a b pre larger extension buffer t word i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl


theorem consistent_input_values (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.matchesLaunchAndQueries p (e.execution.oracle (coord t)))
    (hfinal : e.execution.finalState (coord t)=d.final t) : d.left=a t ∧ d.right=b t := by
  obtain ⟨ha,hb,_⟩:=consistent_thread_accesses p profile initial a b pre larger extension e consistent complete t d valid answers
  obtain ⟨w,hw⟩:=consistent.witness
  have hA : dataEvent t 9 .load (some (bufferAccess p .a t d.left (pre.noWrap .a))) none ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [hfinal,final_events]
    rw [←ha]
    simp [ThreadData.events]
  have hB : dataEvent t 10 .load (some (bufferAccess p .b t d.right (pre.noWrap .b))) none ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [hfinal,final_events]
    rw [←hb]
    simp [ThreadData.events]
  obtain ⟨ia,hreadsA⟩:=actual_buffer_read_bytes p profile initial a b pre larger extension e w.rf w.co w.sc t 9 .a d.left hA
  obtain ⟨ib,hreadsB⟩:=actual_buffer_read_bytes p profile initial a b pre larger extension e w.rf w.co w.sc t 10 .b d.right hB
  constructor
  · apply integerBytes_injective 4
    intro i
    have hv:=consistent_initial_read p profile initial a b pre larger extension e consistent complete w hw ia
      ⟨0,4*t.val+i.val⟩ (integerBytes 4 d.left i) (by change 0≠2;decide) (hreadsA i)
    exact hv.trans (pre.inputA t i)
  · apply integerBytes_injective 4
    intro i
    have hv:=consistent_initial_read p profile initial a b pre larger extension e consistent complete w hw ib
      ⟨1,4*t.val+i.val⟩ (integerBytes 4 d.right i) (by change 1≠2;decide) (hreadsB i)
    exact hv.trans (pre.inputB t i)


theorem complete_final_of_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.matchesLaunchAndQueries p (e.execution.oracle (coord t))) : e.execution.finalState (coord t)=d.final t := by
  rw [← finalState_eq p profile initial a b pre larger extension e.execution (coord t)]
  exact TwoThreadAdd.Unified.complete_final_of_data p profile initial
    (originalObserved p profile initial a b pre larger e)
    ((complete_iff p profile initial a b pre larger extension e.execution).mpr complete) t d valid answers

theorem consistent_data_inputs (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (t : Tid) (d : ThreadData) (valid : d.valid p t)
    (answers : d.matchesLaunchAndQueries p (e.execution.oracle (coord t))) : d.left=a t ∧ d.right=b t :=
  consistent_input_values p profile initial a b pre larger extension e consistent complete t d valid answers
    (complete_final_of_data p profile initial a b pre larger extension e complete t d valid answers)


theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (t : Tid) :
    ∃ id,(e.toGraph rf co sc).event? id=some
      (dataEvent t 12 .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c)))) ∧
      ∀ i : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨2,4*t.val+i.val⟩ (integerBytes 4 (a t+b t) i) := by
  obtain ⟨d,hd,ha,_,_,hfinal⟩:=complete_run_normal_form p profile t
    (e.execution.oracle (coord t)) (e.execution.steps (coord t)) ((complete_iff p profile initial a b pre larger extension e.execution).mpr complete (coord t))
  obtain ⟨_,_,hc⟩:=consistent_thread_accesses p profile initial a b pre larger extension e consistent complete t d hd ha
  obtain ⟨hl,hr⟩:=consistent_data_inputs p profile initial a b pre larger extension e consistent complete t d hd ha
  have ht : dataEvent t 12 .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c))) ∈
      e.execution.threadEvents (coord t) := by
    change _ ∈ (e.execution.finalState (coord t)).events
    rw [← finalState_eq p profile initial a b pre larger extension e.execution (coord t)]
    change _ ∈ (MachineState.run program geometry (coord t) profile (memory p)
      (e.execution.oracle (coord t)) (e.execution.steps (coord t))).events
    rw [hfinal,final_events]
    rw [←hl,←hr,←hc]
    simp [ThreadData.events]
  have he:=raw_event_in_observed p profile initial a b pre larger extension e _ ((e.execution.event_mem _).mpr ⟨coord t,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro i
  refine ⟨dataOperation t .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c))),?_,
    bufferAccess p .c t (a t+b t) (pre.noWrap .c),rfl,
    (bufferAccess p .c t (a t+b t) (pre.noWrap .c)).footprint.byteAt i,
    MemoryAccess.atAddress_byteAt (bufferAccess p .c t (a t+b t) (pre.noWrap .c)) i,
    buffer_byte_resolves p initial a b pre larger extension .c t (a t+b t) i⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid]
  rfl


theorem consistent_output_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (t : Tid) (i : Fin 4) (id : Nat)
    (hid : (w.graph e).event? id=some
      (dataEvent t 12 .store none (some (bufferAccess p .c t (a t+b t) (pre.noWrap .c)))))
    (other : Nat) (value : SymbolicByte)
    (hwrite : (w.graph e).toByteGraph.writes other ⟨2,4*t.val+i.val⟩ value) :
    other=id ∧ value=integerBytes 4 (a t+b t) i := by
  obtain ⟨threadIndex,d,hd,ha,hevent,hphysical⟩:=complete_actual_write p profile initial a b pre larger extension e complete w.rf w.co w.sc
    other ⟨2,4*t.val+i.val⟩ value hwrite
  obtain ⟨_,_,hc⟩:=consistent_thread_accesses p profile initial a b pre larger extension e consistent complete threadIndex d hd ha
  obtain ⟨hl,hr⟩:=consistent_data_inputs p profile initial a b pre larger extension e consistent complete threadIndex d hd ha
  rw [hc] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_physical_index p initial a b pre larger extension .c threadIndex (d.left+d.right)
    ⟨2,4*t.val+i.val⟩ value hphysical
  have hoff:=congrArg PhysicalByte.offset hbyte
  have htx : threadIndex=t := by
    apply Fin.ext
    have hi:=i.isLt
    have hj:=j.isLt
    change 4*t.val+i.val=4*threadIndex.val+j.val at hoff
    omega
  subst threadIndex
  have hij : j=i := by
    apply Fin.ext
    change 4*t.val+i.val=4*t.val+j.val at hoff
    omega
  subst j
  constructor
  · apply hw.programPoints other id ⟨thread t,12,0,0⟩
    · change (w.graph e).programPoint other=_
      simp [ConsistencyWitness.graph,ExecutionGraph.programPoint,hevent,dataEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hid,dataEvent,Event.programPoint,EventOrigin.programPoint]
  · simpa only [hl,hr] using hvalue


theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat) (t : Tid) (i : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨2,4*t.val+i.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some (observerEvent geometry.launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨2,4*t.val+i.val⟩ (e.observed ⟨2,4*t.val+i.val⟩) := by
  have hlayout:=pre_buffer_layout p initial a b pre .c (4*t.val+i.val)
    (by have ht:=t.isLt;have hi:=i.isLt;omega)
  have newLayout := extension.layout _ _ hlayout
  have hcover:=e.domain.covers 0 (BitVec.ofNat 64 (p.c+(4*t.val+i.val))) ⟨2,4*t.val+i.val⟩ newLayout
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
  · change access.atPhysical larger.layout ⟨2,4*t.val+i.val⟩ (e.observed ⟨2,4*t.val+i.val⟩)
    change access.atPhysical larger.layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead


theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a b : Tid → Word) (pre : Pre p initial a b) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) : Post a b e.observe := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial a b pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  intro t i
  let byte : PhysicalByte:=⟨2,4*t.val+i.val⟩
  let value:=integerBytes 4 (a t+b t) i
  obtain ⟨write,hwriteEvent,hwriteBytes⟩:=consistent_output_event p profile initial a b pre larger extension e consistent complete w.rf w.co w.sc t
  have hwrite : (w.graph e).toByteGraph.writes write byte value := hwriteBytes i
  have hunique:=consistent_output_write_unique p profile initial a b pre larger extension e consistent complete w hw t i write hwriteEvent
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩:=output_observer_read p profile initial a b pre larger extension e w.rf w.co w.sc t i
  have hfree:=observer_operation_no_race p profile initial a b pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers read site hs hreadEvent
  have huntainted : ¬(w.graph e).toByteGraph.tainted (w.graph e).po (w.cause e) read byte := by
    rintro (⟨other,written,_,hrace,_⟩ | ⟨other,last,written,lastValue,ho,hl,hrace,_⟩)
    · exact (hfree other).1 hrace
    · have heq: other=last := (hunique other written ho).1.trans (hunique last lastValue hl).1.symm
      obtain ⟨_,hconflict,_,_,_⟩:=hrace
      exact hconflict.1 heq
  have hvis : (w.cause e) byte write read := by
    have hws : (w.graph e).toByteGraph.writes write site.physical value := by simpa only [hphysical] using hwrite
    have hv:=write_cause_to_observer p profile initial a b pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
      read write site hs hreadEvent value hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers
      ⟨2,4*t.val+i.val⟩ write read
    simpa only [hphysical] using hv
  have hlatest : ∀ source,(w.graph e).toByteGraph.sourceExists byte source →
      source=.event write ∨ (w.graph e).toByteGraph.co byte source (.event write) := by
    intro source hsource
    cases source with
    | initial => exact Or.inr (laws.coherenceStructure.2.2.2 byte write value hwrite)
    | event other =>
      obtain ⟨written,hwritten⟩:=hsource
      exact Or.inl (congrArg WriteSource.event (hunique other written hwritten).1)
  have hv:=ByteGraph.observer_value_of_latest (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values laws.writeBeforeRead read write byte (e.observed byte) value hread huntainted hwrite
    (fun written h=>(hunique write written h).2) hvis hlatest
  have hlayout:=pre_buffer_layout p initial a b pre .c (4*t.val+i.val)
    (by have ht:=t.isLt;have hi:=i.isLt;omega)
  exact (e.observe_allocated 0 (BitVec.ofNat 64 (p.c+(4*t.val+i.val))) byte (extension.layout _ _ hlayout)).trans hv


#print axioms complete_execution_event_normal_form
#print axioms consistent_initial_read
#print axioms consistent_input_values
#print axioms consistent_output_event
#print axioms consistent_output_write_unique
#print axioms universal_correctness
end TwoThreadAdd.Unified.NativeFrame
