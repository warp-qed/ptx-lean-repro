
import Kernels.FlashAttention.StoreUniquenessProof
namespace FlashAttention
open PTX.Model

def outputCell (p : Params) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) : Fin (p.elements .o) :=
  ⟨row p thread*p.d.toNat+col p thread,matrix_cell_lt hr hc⟩

noncomputable def outputValue (p : Params) (q : Matrix p.m.toNat p.d.toNat)
    (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) : ℝ :=
  attention p q k v alpha ⟨row p thread,hr⟩ ⟨col p thread,hc⟩

theorem buffer_access_physical (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (buffer : Buffer)
    (i : Fin (p.elements buffer)) (value : ℝ) (byte : PhysicalByte) (written : SymbolicByte)
    (h : (bufferAccess p buffer i value (pre.noWrap buffer)).atPhysical (memory (initial:=initial) p).layout byte written) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ written=realBytes .f32 value j := by
  obtain ⟨j,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have hr:=buffer_byte_resolves p initial q k v alpha pre buffer i value j
  exact ⟨j,Option.some.inj (hl.symm.trans hr),hv.symm⟩

theorem row_active_of_lt (p : Params) (thread : ThreadCoord (geometry p))
    (nowrap : p.gridRows*p.blockRows≤2^32) (hr : row p thread<p.m.toNat) :
    rowInactive p thread p.m=false := by
  change decide (p.m.toNat≤(rowWord p thread).toNat)=false
  have hword : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread nowrap
  rw [hword]
  simp [Nat.not_le.mpr hr]

theorem col_active_of_lt (p : Params) (thread : ThreadCoord (geometry p))
    (nowrap : p.gridCols*p.blockCols≤2^32) (hc : col p thread<p.d.toNat) :
    colInactive p thread p.d=false := by
  change decide (p.d.toNat≤(colWord p thread).toNat)=false
  have hword : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread nowrap
  rw [hword]
  simp [Nat.not_le.mpr hc]

theorem output_cell_injective (p : Params) (first second : ThreadCoord (geometry p))
    (hf : col p first<p.d.toNat) (hs : col p second<p.d.toNat)
    (h : row p first*p.d.toNat+col p first=row p second*p.d.toNat+col p second) :
    first=second := by
  apply coordinates_injective p
  have hc : col p first=col p second := by
    have hm:=congrArg (fun n=>n%p.d.toNat) h
    simpa [Nat.add_mod,Nat.mod_eq_of_lt hf,Nat.mod_eq_of_lt hs] using hm
  have hr : row p first=row p second := by
    have positive : 0<p.d.toNat:=Nat.zero_lt_of_lt hf
    have hm : row p first*p.d.toNat=row p second*p.d.toNat:=by omega
    exact Nat.mul_right_cancel positive hm
  exact Prod.ext hr hc

theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    ∃ id : Nat,
      (w.graph e).event? id=some (outputEvent p thread (outputInstruction (initial:=initial) p profile thread (e.execution.oracle thread))
        (bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o))) ∧
      ∀ byte : Fin 4,(w.graph e).toByteGraph.writes id ⟨3,4*(outputCell p thread hr hc).val+byte.val⟩
        (realBytes .f32 (outputValue p q k v alpha thread hr hc) byte) := by
  have hrow:=row_active_of_lt p thread pre.rowNoWrap hr
  have hcol:=col_active_of_lt p thread pre.colNoWrap hc
  obtain ⟨hr',hc',division,pc,running,runDivision,finalState⟩:=
    consistent_active_final_state p profile initial q k v alpha pre e consistent complete w constraints thread hrow hcol
  let access:=bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o)
  let event:=outputEvent p thread (outputInstruction (initial:=initial) p profile thread (e.execution.oracle thread)) access
  have present : event∈(e.execution.finalState thread).events := by
    rw [finalState]
    simp [event,outputEvent,outputInstruction,runDivision,access,outputCell,outputValue,
      exitResult,outputResult,MachineState.emitMemory,MachineState.write,MachineState.advance]
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial e event
    ((e.execution.event_mem event).mpr ⟨thread,present⟩))
  refine ⟨id,hid,?_⟩
  intro byte
  refine ⟨⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩,?_,
    access,rfl,access.footprint.byteAt byte,MemoryAccess.atAddress_byteAt access byte,?_⟩
  · change e.events[id]?.bind Event.memory?=_
    rw [hid]
    rfl
  · exact buffer_byte_resolves p initial q k v alpha pre .o (outputCell p thread hr hc)
      (outputValue p q k v alpha thread hr hc) byte

theorem consistent_output_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat)
    (byte : Fin 4) (id : Nat)
    (hid : (w.graph e).event? id=some (outputEvent p thread (outputInstruction (initial:=initial) p profile thread (e.execution.oracle thread))
      (bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o))))
    (other : Nat) (value : SymbolicByte)
    (hwrite : (w.graph e).toByteGraph.writes other ⟨3,4*(outputCell p thread hr hc).val+byte.val⟩ value) :
    other=id ∧ value=realBytes .f32 (outputValue p q k v alpha thread hr hc) byte := by
  obtain ⟨operation,hMemory,access,write,physical⟩:=hwrite
  obtain ⟨actual,hrActual,hcActual,eventAt,accessEq⟩:=
    complete_graph_write_event p profile initial q k v alpha pre e consistent complete w constraints
      other operation access hMemory write
  rw [accessEq] at physical
  obtain ⟨j,byteEq,valueEq⟩:=buffer_access_physical p initial q k v alpha pre .o
    ⟨row p actual*p.d.toNat+col p actual,matrix_cell_lt hrActual hcActual⟩
    (attention p q k v alpha ⟨row p actual,hrActual⟩ ⟨col p actual,hcActual⟩) _ value physical
  have offsetEq:=congrArg PhysicalByte.offset byteEq
  have actualEq : actual=thread := by
    apply output_cell_injective p actual thread hcActual hc
    have hb:=byte.isLt
    have hj:=j.isLt
    change 4*(row p thread*p.d.toNat+col p thread)+byte.val=
      4*(row p actual*p.d.toNat+col p actual)+j.val at offsetEq
    omega
  subst actual
  have jEq : j=byte := by
    apply Fin.ext
    have hb:=byte.isLt
    have hj:=j.isLt
    change 4*(row p thread*p.d.toNat+col p thread)+byte.val=
      4*(row p thread*p.d.toNat+col p thread)+j.val at offsetEq
    omega
  subst j
  constructor
  · apply constraints.programPoints other id
      ⟨(geometry p).threadId thread,outputInstruction (initial:=initial) p profile thread (e.execution.oracle thread),0,0⟩
    · change e.events[other]?.bind Event.programPoint=_
      rw [eventAt]
      rfl
    · simp [ExecutionGraph.programPoint,hid,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact valueEq

#print axioms buffer_access_physical
#print axioms row_active_of_lt
#print axioms col_active_of_lt
#print axioms output_cell_injective
#print axioms consistent_output_event
#print axioms consistent_output_write_unique

def outputThread (p : Params) (hrp : 0<p.blockRows) (hcp : 0<p.blockCols)
    (hr : p.m.toNat≤p.gridRows*p.blockRows) (hc : p.d.toNat≤p.gridCols*p.blockCols)
    (r : Fin p.m.toNat) (c : Fin p.d.toNat) : ThreadCoord (geometry p) :=
  ⟨⟨⟨c.val/p.blockCols,(Nat.div_lt_iff_lt_mul hcp).mpr (lt_of_lt_of_le c.isLt hc)⟩,
     ⟨r.val/p.blockRows,(Nat.div_lt_iff_lt_mul hrp).mpr (lt_of_lt_of_le r.isLt hr)⟩,
     ⟨0,by change 0<1;decide⟩⟩,
   ⟨⟨c.val%p.blockCols,Nat.mod_lt _ hcp⟩,
     ⟨r.val%p.blockRows,Nat.mod_lt _ hrp⟩,
     ⟨0,by change 0<1;decide⟩⟩⟩


theorem output_thread_row (p : Params) (hrp : 0<p.blockRows) (hcp : 0<p.blockCols)
    (hr : p.m.toNat≤p.gridRows*p.blockRows) (hc : p.d.toNat≤p.gridCols*p.blockCols)
    (r : Fin p.m.toNat) (c : Fin p.d.toNat) :
    row p (outputThread p hrp hcp hr hc r c)=r.val := by
  change (r.val/p.blockRows)*p.blockRows+r.val%p.blockRows=r.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div r.val p.blockRows

theorem output_thread_col (p : Params) (hrp : 0<p.blockRows) (hcp : 0<p.blockCols)
    (hr : p.m.toNat≤p.gridRows*p.blockRows) (hc : p.d.toNat≤p.gridCols*p.blockCols)
    (r : Fin p.m.toNat) (c : Fin p.d.toNat) :
    col p (outputThread p hrp hcp hr hc r c)=c.val := by
  change (c.val/p.blockCols)*p.blockCols+c.val%p.blockCols=c.val
  simpa [Nat.add_comm,Nat.mul_comm] using Nat.mod_add_div c.val p.blockCols


theorem output_observer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (j : Fin 4) :
    ∃ site ∈ e.domain.sites,site.physical=⟨3,4*(outputCell p thread hr hc).val+j.val⟩ ∧
      ∃ id,(e.toGraph rf co sc).event? id=some
        (observerEvent (geometry p).launch site (e.observed site.physical)) ∧
      (e.toGraph rf co sc).toByteGraph.reads id ⟨3,4*(outputCell p thread hr hc).val+j.val⟩
        (e.observed ⟨3,4*(outputCell p thread hr hc).val+j.val⟩) := by
  have hcell : (outputCell p thread hr hc).val<p.elements .o := (outputCell p thread hr hc).isLt
  have hlayout:=pre_buffer_layout p initial q k v alpha pre .o (4*(outputCell p thread hr hc).val+j.val)
    (by have hj:=j.isLt;omega)
  have hcover:=e.domain.covers p.launch.device
    (BitVec.ofNat 64 (p.o.toNat+(4*(outputCell p thread hr hc).val+j.val))) ⟨3,4*(outputCell p thread hr hc).val+j.val⟩ hlayout
  obtain ⟨site,hs,hphysical⟩:=List.mem_map.mp hcover
  have hmem : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.observerEvents :=
    List.mem_map.mpr ⟨site,hs,rfl⟩
  have hglobal : observerEvent (geometry p).launch site (e.observed site.physical) ∈ e.events :=
    List.mem_append_right _ hmem
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp hglobal
  refine ⟨site,hs,hphysical,id,hid,?_⟩
  obtain ⟨op,access,hm,hreadSlot,hphysicalRead⟩:=e.observer_reads_site site hs
  refine ⟨op,?_,access,hreadSlot,?_⟩
  · change e.events[id]?.bind Event.memory?=some op
    rw [hid];exact hm
  · change access.atPhysical (memory (initial:=initial) p).layout ⟨3,4*(outputCell p thread hr hc).val+j.val⟩ (e.observed ⟨3,4*(outputCell p thread hr hc).val+j.val⟩)
    change access.atPhysical (memory (initial:=initial) p).layout site.physical (e.observed site.physical) at hphysicalRead
    simpa only [hphysical] using hphysicalRead

theorem consistent_output_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (j : Fin 4) :
    e.observe ⟨3,4*(outputCell p thread hr hc).val+j.val⟩=
      realBytes .f32 (outputValue p q k v alpha thread hr hc) j := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  let byte : PhysicalByte:=⟨3,4*(outputCell p thread hr hc).val+j.val⟩
  let value:=realBytes .f32 (outputValue p q k v alpha thread hr hc) j
  obtain ⟨write,hwriteEvent,hwriteBytes⟩ :=
    consistent_output_event p profile initial q k v alpha pre e consistent complete w hw thread hr hc
  have hwrite : (w.graph e).toByteGraph.writes write byte value:=hwriteBytes j
  have hunique:=consistent_output_write_unique p profile initial q k v alpha pre e consistent complete
    w hw thread hr hc j write hwriteEvent
  obtain ⟨site,hs,hphysical,read,hreadEvent,hread⟩ :=
    output_observer_read p profile initial q k v alpha pre e w.rf w.co w.sc thread hr hc j
  have hfree:=observer_operation_no_race p profile initial e complete w.rf w.co w.sc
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
    have hv:=write_cause_to_observer p profile initial e complete w.rf w.co w.sc
      w.barriers w.mbarriers read write site hs hreadEvent value hws
    change (e.toGraph w.rf w.co w.sc).wgmmaAwareCause w.barriers w.mbarriers
      ⟨3,4*(outputCell p thread hr hc).val+j.val⟩ write read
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
  have hcell : (outputCell p thread hr hc).val<p.elements .o := (outputCell p thread hr hc).isLt
  have hlayout:=pre_buffer_layout p initial q k v alpha pre .o (4*(outputCell p thread hr hc).val+j.val)
    (by have hj:=j.isLt;omega)
  exact (e.observe_allocated p.launch.device
    (BitVec.ofNat 64 (p.o.toNat+(4*(outputCell p thread hr hc).val+j.val))) byte hlayout).trans hv


#print axioms output_observer_read
#print axioms consistent_output_bytes

-- Universal
theorem universal_correctness (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e)
    (complete : e.execution.Complete) : Post p q k v alpha e.observe := by
  intro i
  let cell:=i.val/4
  have hcell : cell<p.m.toNat*p.d.toNat := by have hi:=i.isLt;dsimp [cell];omega
  have hn : 0<p.d.toNat := by
    by_contra hz
    have hz : p.d.toNat=0 := by omega
    simp [hz] at hcell
  let r : Fin p.m.toNat:=⟨cell/p.d.toNat,(Nat.div_lt_iff_lt_mul hn).mpr hcell⟩
  let c : Fin p.d.toNat:=⟨cell%p.d.toNat,Nat.mod_lt _ hn⟩
  let j : Fin 4:=⟨i.val%4,by omega⟩
  have hrp : 0<p.blockRows:=pre.geometry.2.2.2.2.1
  have hcp : 0<p.blockCols:=pre.geometry.2.2.2.1
  let thread:=outputThread p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hrow : row p thread=r.val:=output_thread_row p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hcol : col p thread=c.val:=output_thread_col p hrp hcp pre.rowCoverage pre.colCoverage r c
  have hr : row p thread<p.m.toNat:=by rw [hrow];exact r.isLt
  have hc : col p thread<p.d.toNat:=by rw [hcol];exact c.isLt
  have hindex : (outputCell p thread hr hc).val=cell := by
    change row p thread*p.d.toNat+col p thread=cell
    rw [hrow,hcol]
    dsimp [r,c]
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div cell p.d.toNat
  have hbyte : 4*cell+j.val=i.val := by dsimp [cell,j];omega
  have hvalue:=consistent_output_bytes p profile initial q k v alpha pre e consistent complete thread hr hc j
  have hrfin : (⟨row p thread,hr⟩ : Fin p.m.toNat)=r := Fin.ext hrow
  have hcfin : (⟨col p thread,hc⟩ : Fin p.d.toNat)=c := Fin.ext hcol
  change e.observe ⟨3,i.val⟩=realBytes .f32 (attention p q k v alpha r c) j
  simpa only [hindex,hbyte,outputValue,hrfin,hcfin] using hvalue

#print axioms universal_correctness


end FlashAttention
