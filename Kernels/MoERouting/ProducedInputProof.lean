import Kernels.MoERouting.RawWriteProof
import Kernels.MoERouting.InputValueProof

namespace MoERouting.HistoryTrace
open PTX.Model
set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- A real canonical input event reads only its actual buffer's four
physical bytes. This classification covers the entire represented access,
not just the one byte whose value is later proved. -/
theorem address_input_event_reads (p : Params) (facts : AddressFacts p)
    (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin p.n.toNat)
    (bytes : Fin 4 → SymbolicByte) (clock id : Nat)
    (event : (e.toGraph rf co sc).event? id=some (inputEvent p thread clock
      (bufferAccess p buffer i bytes (facts.noWrap buffer))))
    (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (e.toGraph rf co sc).toByteGraph.reads id byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=bytes j := by
  let actualAccess:=bufferAccess p buffer i bytes (facts.noWrap buffer)
  let operation : MemoryOperation SymbolicByte:=
    ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some actualAccess,none⟩
  have actualRecord : (e.toGraph rf co sc).memory? id=some operation := by
    rw [ExecutionGraph.memory?,event]
    rfl
  obtain ⟨other,record,access,selected,physical⟩:=reading
  have same : other=operation := Option.some.inj (record.symm.trans actualRecord)
  subst other
  have accessSame : actualAccess=access:=Option.some.inj selected
  subst access
  change actualAccess.atPhysical (memory p).layout byte value at physical
  exact address_buffer_access_physical p facts buffer i bytes byte value physical

theorem address_input_event_byte (p : Params) (facts : AddressFacts p)
    (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin p.n.toNat)
    (bytes : Fin 4 → SymbolicByte) (clock id : Nat)
    (event : (e.toGraph rf co sc).event? id=some (inputEvent p thread clock
      (bufferAccess p buffer i bytes (facts.noWrap buffer))))
    (j : Fin 4) :
    (e.toGraph rf co sc).toByteGraph.reads id ⟨allocation buffer,4*i.val+j.val⟩ (bytes j) := by
  let access:=bufferAccess p buffer i bytes (facts.noWrap buffer)
  refine ⟨⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩,
    ?_,access,rfl,access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
    address_buffer_byte_resolves p facts buffer i bytes j⟩
  change e.events[id]?.bind Event.memory?=_
  change e.events[id]?=_ at event
  rw [event]
  rfl

theorem address_completed_active_data (p : Params) (facts : AddressFacts p) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial))
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (hi : index p thread<p.n.toNat) :
    ∃ (d : ThreadData) (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte),
      d.valid p thread ∧ d.launchAndQueries p (e.execution.oracle thread) ∧
      e.execution.finalState thread=d.final p thread ∧ d.outcome=.active left right read0 read1 write := by
  obtain ⟨d,hd,ha,hfinal⟩:=complete_thread_data p profile thread
    (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
  obtain ⟨_,_,_,hn⟩:=address_data_parameters p facts profile initial e complete thread d hd ha
  cases ho : d.outcome with
  | inactive=>
    have hv:=hd.2.2.2.2
    rw [ho] at hv
    rw [hn] at hv
    change decide (p.n.toNat≤(indexWord p thread).toNat)=true at hv
    have hle:=of_decide_eq_true hv
    have hword : (indexWord p thread).toNat=index p thread:=index_word_no_wrap p thread facts.indexNoWrap
    omega
  | active left right read0 read1 write=>exact ⟨d,left,right,read0,read1,write,hd,ha,hfinal,ho⟩

theorem address_output_event_for_data (p : Params) (facts : AddressFacts p)
    (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread) (answers : d.launchAndQueries p (e.execution.oracle thread))
    (final : e.execution.finalState thread=d.final p thread)
    (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte)
    (kind : d.outcome=.active left right read0 read1 write) :
    ∃ id,(e.toGraph rf co sc).event? id=some (outputEvent p thread write) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id
        ⟨2,4*index p thread+j.val⟩ (integerBytes 4 (routeWord left right) j) := by
  obtain ⟨hi,_,_,canonical⟩:=address_active_accesses p facts profile initial e complete
    thread d valid answers left right read0 read1 write kind
  have member : outputEvent p thread write∈e.execution.threadEvents thread := by
    change _∈(e.execution.finalState thread).events
    rw [final,final_events p thread d valid]
    simp [ThreadData.events,kind]
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial e _
    ((e.execution.event_mem _).mpr ⟨thread,member⟩))
  refine ⟨id,event,?_⟩
  intro j
  rw [canonical] at event
  let access:=bufferAccess p .route ⟨index p thread,hi⟩
    (integerBytes 4 (routeWord left right)) (facts.noWrap .route)
  refine ⟨outputOperation p thread access,?_,access,rfl,access.footprint.byteAt j,
    MemoryAccess.atAddress_byteAt access j,address_buffer_byte_resolves p facts .route
      ⟨index p thread,hi⟩ (integerBytes 4 (routeWord left right)) j⟩
  change e.events[id]?.bind Event.memory?=_
  change e.events[id]?=_ at event
  rw [event]
  rfl

#print axioms address_completed_active_data
#print axioms address_output_event_for_data
#print axioms address_input_event_reads
#print axioms address_input_event_byte
end MoERouting.HistoryTrace
