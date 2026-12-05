
import Kernels.FlashAttention.WitnessOrderProof
namespace FlashAttention.Witness
open PTX.Model
open FlashAttention.Outer

theorem event_case_write (p : Params) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha) (thread : ThreadCoord (geometry p))
    (event : Event SymbolicByte) (classification : EventCase p initial q k v alpha pre thread event)
    (operation : MemoryOperation SymbolicByte) (access : MemoryAccess SymbolicByte)
    (eventMemory : event.memory?=some operation) (write : operation.write=some access) :
    ∃ (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat),
      event=outputEvent p thread (loopTime p p.n.toNat+4)
        (bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o)) ∧
      access=bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o) := by
  cases classification with
  | start=>cases eventMemory
  | parameter slot=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    cases write
  | qLoad hr hc key d=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    cases write
  | kLoad hr hc key d=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    cases write
  | vLoad hr hc key=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    cases write
  | output hr hc=>
    have opEq:=Option.some.inj eventMemory
    subst operation
    exact ⟨hr,hc,rfl,(Option.some.inj write).symm⟩
  | rowExit=>cases eventMemory
  | colExit=>cases eventMemory
  | activeExit=>cases eventMemory

theorem graph_write_cases (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (write : ((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    ∃ (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) (j : Fin 4),
      ((observed p profile initial q k v alpha pre).toGraph rf co sc).event? id=
        some (outputEvent p thread (loopTime p p.n.toNat+4)
          (bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o))) ∧
      byte=⟨3,4*(outputCell p thread hr hc).val+j.val⟩ ∧
      value=realBytes .f32 (outputValue p q k v alpha thread hr hc) j := by
  obtain ⟨operation,eventMemory,access,writeSlot,physical⟩:=write
  rcases graph_memory_cases p profile initial (observed p profile initial q k v alpha pre)
      rf co sc id operation eventMemory with
    ⟨thread,event,member,eventAt,memoryAt⟩ | ⟨site,hs,rfl,eventAt⟩
  · change event∈(execution p profile initial q k v alpha).threadEvents thread at member
    have classification:=execution_event_classified p profile initial q k v alpha pre thread event member
    obtain ⟨hr,hc,eventEq,accessEq⟩:=event_case_write p initial q k v alpha pre thread event classification
      operation access memoryAt writeSlot
    rw [eventEq] at eventAt
    rw [accessEq] at physical
    obtain ⟨j,byteEq,valueEq⟩:=buffer_access_physical p initial q k v alpha pre .o
      (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) byte value physical
    exact ⟨thread,hr,hc,j,eventAt,byteEq,valueEq⟩
  · cases writeSlot

theorem writes_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (first other : Nat) (byte : PhysicalByte) (value written : SymbolicByte)
    (firstWrite : ((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.writes first byte value)
    (otherWrite : ((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.writes other byte written) :
    first=other ∧ value=written := by
  obtain ⟨firstThread,hrFirst,hcFirst,jFirst,firstAt,firstByte,firstValue⟩:=
    graph_write_cases p profile initial q k v alpha pre rf co sc first byte value firstWrite
  obtain ⟨lastThread,hrLast,hcLast,jLast,lastAt,lastByte,lastValue⟩:=
    graph_write_cases p profile initial q k v alpha pre rf co sc other byte written otherWrite
  have offsetEq:=congrArg PhysicalByte.offset (firstByte.symm.trans lastByte)
  have threadEq : firstThread=lastThread := by
    apply output_cell_injective p firstThread lastThread hcFirst hcLast
    have ha:=jFirst.isLt
    have hb:=jLast.isLt
    change 4*(row p firstThread*p.d.toNat+col p firstThread)+jFirst.val=
      4*(row p lastThread*p.d.toNat+col p lastThread)+jLast.val at offsetEq
    omega
  subst lastThread
  have jEq : jFirst=jLast := by
    apply Fin.ext
    change 4*(row p firstThread*p.d.toNat+col p firstThread)+jFirst.val=
      4*(row p firstThread*p.d.toNat+col p firstThread)+jLast.val at offsetEq
    omega
  subst jLast
  constructor
  · apply program_points_unique p profile initial q k v alpha pre rf co sc first other
      ⟨(geometry p).threadId firstThread,loopTime p p.n.toNat+4,0,0⟩
    · simp [ExecutionGraph.programPoint,firstAt,outputEvent,Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,lastAt,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · exact firstValue.trans lastValue.symm

theorem write_result (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (write : ((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    value=resultMemory p initial q k v alpha byte := by
  obtain ⟨thread,hr,hc,j,eventAt,byteEq,valueEq⟩:=
    graph_write_cases p profile initial q k v alpha pre rf co sc id byte value write
  subst byte
  have cellLt : row p thread*p.d.toNat+col p thread<p.m.toNat*p.d.toNat:=matrix_cell_lt hr hc
  have index : 4*(row p thread*p.d.toNat+col p thread)+j.val<4*(p.m.toNat*p.d.toNat):=by
    have hj:=j.isLt;omega
  unfold resultMemory
  simp only [reduceIte]
  split
  · exact valueEq.trans (matrixByte_cell (attention p q k v alpha) ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ j index).symm
  · rename_i outside
    exact False.elim (outside index)

#print axioms event_case_write
#print axioms graph_write_cases
#print axioms writes_unique
#print axioms write_result

theorem output_event_exists (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.d.toNat) :
    ∃ id : Nat,
      ((observed p profile initial q k v alpha pre).toGraph rf co sc).event? id=
        some (outputEvent p thread (loopTime p p.n.toNat+4)
          (bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o))) ∧
      ∀ j : Fin 4,((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.writes id
        ⟨3,4*(outputCell p thread hr hc).val+j.val⟩ (realBytes .f32 (outputValue p q k v alpha thread hr hc) j) := by
  let e:=observed p profile initial q k v alpha pre
  let access:=bufferAccess p .o (outputCell p thread hr hc) (outputValue p q k v alpha thread hr hc) (pre.noWrap .o)
  let event:=outputEvent p thread (loopTime p p.n.toNat+4) access
  have hrow:=row_active_of_lt p thread pre.rowNoWrap hr
  have hcol:=col_active_of_lt p thread pre.colNoWrap hc
  have rawPresent : event∈(execution p profile initial q k v alpha).threadEvents thread := by
    change event∈(runState (initial:=initial) p profile thread (oracle p q k v alpha thread) (steps p thread)).events
    simp only [steps,hrow,hcol,Bool.false_eq_true,reduceIte]
    rw [active_trace p profile initial q k v alpha pre thread hr hc]
    simp [activeEvents,event,access]
  have present : event∈e.events:=raw_event_in_observed p profile initial e event
    ((e.execution.event_mem event).mpr ⟨thread,rawPresent⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp present
  refine ⟨id,hid,?_⟩
  intro j
  refine ⟨⟨.gpuThread ((geometry p).threadId thread),.store,⟨.weak,none,.generic⟩,none,some access⟩,?_,
    access,rfl,access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,?_⟩
  · change e.events[id]?.bind Event.memory?=_
    rw [hid]
    rfl
  · exact buffer_byte_resolves p initial q k v alpha pre .o (outputCell p thread hr hc)
      (outputValue p q k v alpha thread hr hc) j

theorem output_byte_written (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset : Fin (4*(p.m.toNat*p.d.toNat))) :
    ∃ id value,((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.writes id ⟨3,offset.val⟩ value := by
  let cell:=offset.val/4
  have cellLt : cell<p.m.toNat*p.d.toNat:=by have hi:=offset.isLt;dsimp [cell];omega
  have positive : 0<p.d.toNat := by
    by_contra hn
    have hz : p.d.toNat=0:=by omega
    simp [hz] at cellLt
  let r : Fin p.m.toNat:=⟨cell/p.d.toNat,(Nat.div_lt_iff_lt_mul positive).mpr cellLt⟩
  let c : Fin p.d.toNat:=⟨cell%p.d.toNat,Nat.mod_lt _ positive⟩
  let j : Fin 4:=⟨offset.val%4,by omega⟩
  have rowBlock : 0<p.blockRows:=pre.geometry.2.2.2.2.1
  have colBlock : 0<p.blockCols:=pre.geometry.2.2.2.1
  let thread:=outputThread p rowBlock colBlock pre.rowCoverage pre.colCoverage r c
  have hrow : row p thread=r.val:=output_thread_row p rowBlock colBlock pre.rowCoverage pre.colCoverage r c
  have hcol : col p thread=c.val:=output_thread_col p rowBlock colBlock pre.rowCoverage pre.colCoverage r c
  have hr : row p thread<p.m.toNat:=by rw [hrow];exact r.isLt
  have hc : col p thread<p.d.toNat:=by rw [hcol];exact c.isLt
  have index : (outputCell p thread hr hc).val=cell := by
    change row p thread*p.d.toNat+col p thread=cell
    rw [hrow,hcol]
    dsimp [r,c]
    simpa [Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div cell p.d.toNat
  have byteIndex : 4*cell+j.val=offset.val:=by dsimp [cell,j];omega
  obtain ⟨id,eventAt,writes⟩:=output_event_exists p profile initial q k v alpha pre rf co sc thread hr hc
  exact ⟨id,_,by simpa only [index,byteIndex] using writes j⟩

theorem no_write_result_initial (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (q : Matrix p.m.toNat p.d.toNat) (k v : Matrix p.n.toNat p.d.toNat) (alpha : ℝ)
    (pre : Pre p initial q k v alpha)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (byte : PhysicalByte)
    (noWrite : ¬∃ id value,((observed p profile initial q k v alpha pre).toGraph rf co sc).toByteGraph.writes id byte value) :
    resultMemory p initial q k v alpha byte=initial byte := by
  rcases byte with ⟨allocation,offset⟩
  by_cases output : allocation=3
  · subst allocation
    by_cases bound : offset<4*(p.m.toNat*p.d.toNat)
    · exact False.elim (noWrite (output_byte_written p profile initial q k v alpha pre rf co sc ⟨offset,bound⟩))
    · simp [resultMemory,bound]
  · simp [resultMemory,output]

#print axioms output_event_exists
#print axioms output_byte_written
#print axioms no_write_result_initial

end FlashAttention.Witness
