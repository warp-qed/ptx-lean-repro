import Kernels.MoEExperts.OutputEventProof
import Kernels.MoEExperts.RawWriteProof
import Kernels.MoEExperts.RouteValueProof

namespace MoEExperts.HistoryTrace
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
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin (elements p buffer))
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
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin (elements p buffer))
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

/-- Canonical route addresses follow from actual completed thread data
and original static geometry/arena facts,without knowing the route value. -/
theorem address_route_access (p : Params) (facts : AddressFacts p)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (O : Oracle)
    (valid : d.valid p thread O) (value : BitVec 32) (route : MemoryAccess SymbolicByte)
    (kind : HasRoute d value route) :
    ∃ hr : row p thread<p.arena.n.toNat,
      route=bufferAccess p 0 ⟨row p thread,hr⟩ (integerBytes 4 value)
        (address_buffer_no_wrap p facts 0) := by
  obtain ⟨activeRow,_,actual⟩:=route_data_access p thread d O valid value route kind
  have hr:=active_row_lt p thread facts.rowNoWrap activeRow
  have access:=address_buffer_access_valid p facts thread 0 ⟨row p thread,hr⟩ (integerBytes 4 value)
  rw [←route_address_closed p thread facts.rowNoWrap] at access
  exact ⟨hr,Except.ok.inj (actual.symm.trans access)⟩

#print axioms address_route_access
#print axioms address_input_event_reads
#print axioms address_input_event_byte
theorem address_completed_active_data (p : Params) (facts : AddressFacts p) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    ∃ d : ThreadData,d.valid p thread (e.execution.oracle thread) ∧ d.hasOutput ∧
      e.execution.finalState thread=d.final p thread:=by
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
  | unselected value route write=>exact ⟨d,valid,by simp [ThreadData.hasOutput,kind],final⟩
  | selected value route history write=>exact ⟨d,valid,by simp [ThreadData.hasOutput,kind],final⟩

/-- Recover the actual output store and its complete byte access from a
completed active thread,without knowing its mathematical output value. -/
theorem address_output_event_for_data (p : Params) (facts : AddressFacts p)
    (profile : MachineProfile) (initial : InitialMemory) (e : ObservedExecution (kernel p profile initial))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread))
    (final : e.execution.finalState thread=d.final p thread) (active : d.hasOutput) :
    ∃ id access,(e.toGraph rf co sc).event? id=some (outputEvent p thread d.outputClock access) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id (outputByte p thread facts.expertGrids j)
        (realBytes .f32 d.outputValue j) := by
  obtain ⟨access,actual,member⟩:=data_output_access p thread d (e.execution.oracle thread) valid active
  have guards : rowInactive p thread p.arena.n=false ∧ colInactive p thread p.arena.h=false := by
    have dataFacts:=valid.2
    cases kind : d.outcome with
    | rowInactive=>simp [ThreadData.hasOutput,kind] at active
    | colInactive=>simp [ThreadData.hasOutput,kind] at active
    | unselected v r w=>rw [kind] at dataFacts;exact ⟨dataFacts.1,dataFacts.2.1⟩
    | selected v r h w=>rw [kind] at dataFacts;exact ⟨dataFacts.1,dataFacts.2.1⟩
  obtain ⟨hi,canonical⟩:=address_valid_output_access p facts thread d.outputValue access guards.1 guards.2 actual
  have raw : outputEvent p thread d.outputClock access∈e.execution.threadEvents thread := by
    change _∈(e.execution.finalState thread).events
    rw [final,final_events p thread d (e.execution.oracle thread) valid]
    exact member
  obtain ⟨id,event⟩:=List.mem_iff_getElem?.mp (ScalarMemoryRegime.raw_event_in_observed (kernel p profile initial)
    (graphContext p profile initial) e _ ((e.execution.event_mem _).mpr ⟨thread,raw⟩))
  refine ⟨id,access,event,?_⟩
  intro j
  rw [canonical] at event
  let a:=bufferAccess p (outputBuffer p thread facts.expertGrids)
    ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 d.outputValue)
    (address_buffer_no_wrap p facts (outputBuffer p thread facts.expertGrids))
  have layout : (memory p).layout (a.footprint.byteAt j)=some (outputByte p thread facts.expertGrids j) := by
    have resolved:=address_buffer_byte_resolves p facts (outputBuffer p thread facts.expertGrids)
      ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 d.outputValue) j
    simpa only [a,output_buffer_allocation,outputByte] using resolved
  refine ⟨outputOperation p thread a,?_,a,rfl,a.footprint.byteAt j,MemoryAccess.atAddress_byteAt a j,layout⟩
  change e.events[id]?.bind Event.memory?=_
  change e.events[id]?=_ at event
  rw [event]
  rfl

#print axioms address_completed_active_data
#print axioms address_output_event_for_data

end MoEExperts.HistoryTrace
