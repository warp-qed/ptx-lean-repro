import Kernels.MoECombine.NativeInputValueFrameProof
namespace MoECombine.NativeFrame
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem consistent_active_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    ∃ (d : ThreadData) (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte),
      d.valid p thread ∧ d.launchAndQueries p (e.execution.oracle thread) ∧
      e.execution.finalState thread=d.final p thread ∧ d.outcome=.active left right readA readB write := by
  obtain ⟨d,valid,answers,final⟩:=complete_data p profile initial first second pre larger extension e complete thread
  cases kind : d.outcome with
  | rowInactive=>
    have inactive:=valid.2
    rw [kind] at inactive
    change decide (p.arena.n.toNat≤(rowWord p thread).toNat)=true at inactive
    have le:=of_decide_eq_true inactive
    have word : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread pre.rowNoWrap
    omega
  | colInactive=>
    have inactive:=valid.2
    rw [kind] at inactive
    change _ ∧ decide (p.arena.h.toNat≤(colWord p thread).toNat)=true at inactive
    have le:=of_decide_eq_true inactive.2
    have word : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread pre.columnNoWrap
    omega
  | active left right readA readB write=>exact ⟨d,left,right,readA,readB,write,valid,answers,final,kind⟩

theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    ∃ id,(e.toGraph rf co sc).event? id=some (outputEvent p thread
      (bufferAccess p 2 ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
        (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
          second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) (buffer_no_wrap p initial first second pre 2))) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩
        (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
          second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) j) := by
  obtain ⟨d,left,right,readA,readB,write,valid,answers,final,kind⟩:=
    consistent_active_data p profile initial first second pre larger extension e consistent complete thread hr hc
  obtain ⟨hr',hc',hi,ha,hb,hw⟩:=valid_active_accesses p initial first second pre thread d valid
    left right readA readB write kind
  obtain ⟨hr'',hc'',hl,hrr⟩:=consistent_input_values p profile initial first second pre larger extension e consistent complete
    thread d valid final left right readA readB write kind
  have canonical : write=bufferAccess p 2 ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
      (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
        second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) (buffer_no_wrap p initial first second pre 2) := by
    simpa only [hl,hrr] using hw
  have member : outputEvent p thread write∈e.execution.threadEvents thread:=by
    change _∈(e.execution.finalState thread).events
    rw [final,final_events p thread d valid]
    simp [ThreadData.events,kind]
  rw [canonical] at member
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial first second pre larger extension e _ ((e.execution.event_mem _).mpr ⟨thread,member⟩))
  refine ⟨id,event,?_⟩
  intro j
  let access:=bufferAccess p 2 ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
    (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
      second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) (buffer_no_wrap p initial first second pre 2)
  refine ⟨outputOperation p thread access,?_,access,rfl,access.footprint.byteAt j,
    MemoryAccess.atAddress_byteAt access j,extended_buffer_byte_resolves p initial first second pre larger extension 2
      ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
      (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
        second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) j⟩
  change e.events[id]?.bind Event.memory?=_
  rw [event];rfl

theorem consistent_output_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (j : Fin 4) (id : Nat)
    (event : (w.graph e).event? id=some (outputEvent p thread
      (bufferAccess p 2 ⟨row p thread*p.arena.h.toNat+col p thread,matrix_cell_lt hr hc⟩
        (realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
          second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩)) (buffer_no_wrap p initial first second pre 2))))
    (other : Nat) (value : SymbolicByte)
    (written : (w.graph e).toByteGraph.writes other ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ value) :
    other=id ∧ value=realBytes .f32 (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩+
      second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) j := by
  obtain ⟨actual,d,left,right,readA,readB,write,valid,answers,kind,final,actualEvent,access,physical⟩:=
    complete_write_global_access p profile initial first second pre larger extension e complete w.rf w.co w.sc
      other ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ value written
  obtain ⟨har,hac,hi,ha,hb,hw⟩:=valid_active_accesses p initial first second pre actual d valid
    left right readA readB write kind
  obtain ⟨har',hac',hl,hrr⟩:=consistent_input_values p profile initial first second pre larger extension e consistent complete
    actual d valid final left right readA readB write kind
  rw [hw] at physical
  obtain ⟨k,equal,valued⟩:=buffer_physical p initial first second pre larger extension 2
    ⟨row p actual*p.arena.h.toNat+col p actual,hi⟩ (realBytes .f32 (left+right))
    ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ value physical
  have offset:=congrArg PhysicalByte.offset equal
  have same : actual=thread:=by
    apply cell_unique p pre.gridZ pre.blockZ actual thread hac hc
    have hj:=j.isLt
    have hk:=k.isLt
    change 4*(row p thread*p.arena.h.toNat+col p thread)+j.val=
      4*(row p actual*p.arena.h.toNat+col p actual)+k.val at offset
    omega
  subst actual
  have sameByte : k=j:=by
    apply Fin.ext
    change 4*(row p thread*p.arena.h.toNat+col p thread)+j.val=
      4*(row p thread*p.arena.h.toNat+col p thread)+k.val at offset
    omega
  subst k
  constructor
  · apply constraints.programPoints other id ⟨(geometry p).threadId thread,28,0,0⟩
    · change (w.graph e).programPoint other=_
      simp [ConsistencyWitness.graph,ExecutionGraph.programPoint,actualEvent,outputEvent,
        Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,event,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · simpa only [hl,hrr] using valued

#print axioms consistent_active_data
#print axioms consistent_output_event
#print axioms consistent_output_unique
end MoECombine.NativeFrame
