import Kernels.MoECombine.OutputWriteProof
import Kernels.MoECombine.RawWriteProof
import Kernels.MoECombine.InputValueProof

namespace MoECombine.HistoryTrace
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
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin (elements p))
    (bytes : Fin 4 → SymbolicByte) (clock id : Nat)
    (event : (e.toGraph rf co sc).event? id=some (inputEvent p thread clock
      (bufferAccess p buffer i bytes (address_buffer_no_wrap p facts buffer))))
    (byte : PhysicalByte) (value : SymbolicByte)
    (reading : (e.toGraph rf co sc).toByteGraph.reads id byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=bytes j := by
  let actualAccess:=bufferAccess p buffer i bytes (address_buffer_no_wrap p facts buffer)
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
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin (elements p))
    (bytes : Fin 4 → SymbolicByte) (clock id : Nat)
    (event : (e.toGraph rf co sc).event? id=some (inputEvent p thread clock
      (bufferAccess p buffer i bytes (address_buffer_no_wrap p facts buffer))))
    (j : Fin 4) :
    (e.toGraph rf co sc).toByteGraph.reads id ⟨allocation buffer,4*i.val+j.val⟩ (bytes j) := by
  let access:=bufferAccess p buffer i bytes (address_buffer_no_wrap p facts buffer)
  refine ⟨⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩,
    ?_,access,rfl,access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
    address_buffer_byte_resolves p facts buffer i bytes j⟩
  change e.events[id]?.bind Event.memory?=_
  change e.events[id]?=_ at event
  rw [event]
  rfl

#print axioms address_input_event_reads
#print axioms address_input_event_byte
theorem address_completed_active_data (p : Params) (facts : AddressFacts p) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    ∃ (d : ThreadData) (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte),
      d.valid p thread ∧ d.launchAndQueries p (e.execution.oracle thread) ∧
      e.execution.finalState thread=d.final p thread ∧ d.outcome=.active left right readA readB write := by
  obtain ⟨d,valid,answers,final⟩:=completed_thread_data p profile initial e complete thread
  cases kind : d.outcome with
  | rowInactive=>
    have inactive:=valid.2
    rw [kind] at inactive
    change decide (p.arena.n.toNat≤(rowWord p thread).toNat)=true at inactive
    have le:=of_decide_eq_true inactive
    have word : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread facts.rowNoWrap
    omega
  | colInactive=>
    have inactive:=valid.2
    rw [kind] at inactive
    change _ ∧ decide (p.arena.h.toNat≤(colWord p thread).toNat)=true at inactive
    have le:=of_decide_eq_true inactive.2
    have word : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread facts.columnNoWrap
    omega
  | active left right readA readB write=>exact ⟨d,left,right,readA,readB,write,valid,answers,final,kind⟩

theorem address_output_event_for_data (p : Params) (facts : AddressFacts p)
    (profile : MachineProfile) (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (valid : d.valid p thread)
    (final : e.execution.finalState thread=d.final p thread)
    (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte)
    (kind : d.outcome=.active left right readA readB write) :
    ∃ id,(e.toGraph rf co sc).event? id=some (outputEvent p thread write) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id
        ⟨9,4*(row p thread*p.arena.h.toNat+col p thread)+j.val⟩ (realBytes .f32 (left+right) j) := by
  obtain ⟨hr,hc,hi,_,_,canonical⟩:=address_valid_active_accesses p facts thread d valid
    left right readA readB write kind
  have member : outputEvent p thread write∈e.execution.threadEvents thread := by
    change _∈(e.execution.finalState thread).events
    rw [final,final_events p thread d valid]
    simp [ThreadData.events,kind]
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp (ScalarMemoryRegime.raw_event_in_observed (kernel p profile initial)
    (graphContext p profile initial) e _ ((e.execution.event_mem _).mpr ⟨thread,member⟩))
  refine ⟨id,event,?_⟩
  intro j
  rw [canonical] at event
  let access:=bufferAccess p 2 ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
    (realBytes .f32 (left+right)) (address_buffer_no_wrap p facts 2)
  refine ⟨outputOperation p thread access,?_,access,rfl,access.footprint.byteAt j,
    MemoryAccess.atAddress_byteAt access j,address_buffer_byte_resolves p facts 2
      ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 (left+right)) j⟩
  change e.events[id]?.bind Event.memory?=_
  change e.events[id]?=_ at event
  rw [event]
  rfl

#print axioms address_completed_active_data
#print axioms address_output_event_for_data

end MoECombine.HistoryTrace
