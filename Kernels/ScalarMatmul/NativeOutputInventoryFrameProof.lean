import Kernels.ScalarMatmul.NativeHistoryFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem consistent_thread_active_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) :
    ∃ (d : ThreadData) (history : List IterationData) (write : MemoryAccess SymbolicByte),
      d.Valid p thread (e.execution.oracle thread) ∧ d.LaunchArguments p ∧
      e.execution.finalState thread=d.finalState p thread ∧ d.outcome=.active history write := by
  obtain ⟨d,hd,ha,hfinal⟩:=complete_data p profile initial a b pre larger extension e complete thread
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre larger extension e consistent complete thread d ha
  cases ho : d.outcome with
  | rowOut=>
    have valid:=hd
    simp only [ThreadData.Valid,ho,hm] at valid
    change decide (p.m.toNat≤(rowWord p thread).toNat)=true at valid
    have hle:=of_decide_eq_true valid
    have hword : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread pre.rowNoWrap
    omega
  | colOut=>
    have valid:=hd
    simp only [ThreadData.Valid,ho,hm,hn] at valid
    have hcol:=valid.2
    change decide (p.n.toNat≤(colWord p thread).toNat)=true at hcol
    have hle:=of_decide_eq_true hcol
    have hword : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread pre.colNoWrap
    omega
  | active history write=>exact ⟨d,history,write,hd,ha,hfinal,ho⟩

theorem consistent_output_event (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat) :
    ∃ id : Nat,(e.toGraph rf co sc).event? id=some (outputEvent p thread (34+9*p.k.toNat)
      (bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c))) ∧
      ∀ j : Fin 4,(e.toGraph rf co sc).toByteGraph.writes id ⟨2,4*(outputCell p thread hr hc).val+j.val⟩
        (realBytes .f32 (outputProduct p a b thread hr hc) j) := by
  obtain ⟨d,history,write,hd,ha,hfinal,ho⟩ :=
    consistent_thread_active_data p profile initial a b pre larger extension e consistent complete thread hr hc
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre larger extension e consistent complete thread d ha
  obtain ⟨hr2,hc2,hi,hwrite⟩:=consistent_active_output_access p profile initial a b pre larger extension e consistent complete
    thread d hd ha history write ho
  obtain ⟨hr3,hc3,hproduct⟩:=consistent_active_product p profile initial a b pre larger extension e consistent complete
    thread d hd ha hfinal history write ho
  have hcanonical : write=bufferAccess p .c (outputCell p thread hr hc)
      (outputProduct p a b thread hr hc) (pre.noWrap .c) := by
    simpa only [hproduct,outputCell,outputProduct] using hwrite
  have ht : outputEvent p thread (34+9*d.parameters.k.toNat) write ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,thread_data_events d p thread (e.execution.oracle thread) hd]
    simp [ThreadData.events,ho]
  rw [hcanonical,hk] at ht
  have he:=raw_event_in_observed p profile initial a b pre larger extension e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  obtain ⟨id,hid⟩:=List.mem_iff_getElem?.mp he
  refine ⟨id,hid,?_⟩
  intro j
  let access:=bufferAccess p .c (outputCell p thread hr hc)
    (outputProduct p a b thread hr hc) (pre.noWrap .c)
  refine ⟨outputOperation p thread access,?_,access,rfl,
    access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
    buffer_byte_resolves p initial a b pre larger extension .c (outputCell p thread hr hc)
      (outputProduct p a b thread hr hc) j⟩
  change e.events[id]?.bind Event.memory?=_
  rw [hid];rfl

theorem consistent_output_write_unique (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (w : ConsistencyWitness) (hw : CandidateConstraints e w)
    (thread : ThreadCoord (geometry p)) (hr : row p thread<p.m.toNat) (hc : col p thread<p.n.toNat)
    (j : Fin 4) (id : Nat)
    (hid : (w.graph e).event? id=some (outputEvent p thread (34+9*p.k.toNat)
      (bufferAccess p .c (outputCell p thread hr hc) (outputProduct p a b thread hr hc) (pre.noWrap .c))))
    (other : Nat) (value : SymbolicByte)
    (hwrite : (w.graph e).toByteGraph.writes other ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ value) :
    other=id ∧ value=realBytes .f32 (outputProduct p a b thread hr hc) j := by
  obtain ⟨actual,d,history,write,hd,ha,ho,hfinal,hevent,haccess,hphysical⟩ :=
    complete_write_global_access p profile initial a b pre larger extension e complete w.rf w.co w.sc
      other ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ value hwrite
  obtain ⟨hpa,hpb,hpc,hm,hn,hk⟩:=
    consistent_data_parameters p profile initial a b pre larger extension e consistent complete actual d ha
  obtain ⟨hrow,hcol,hi,houtput⟩:=consistent_active_output_access p profile initial a b pre larger extension e consistent complete
    actual d hd ha history write ho
  obtain ⟨hrow2,hcol2,hproduct⟩:=consistent_active_product p profile initial a b pre larger extension e consistent complete
    actual d hd ha hfinal history write ho
  rw [houtput] at hphysical
  obtain ⟨k,hbyte,hvalue⟩:=buffer_access_physical p initial a b pre larger extension .c
    ⟨row p actual*p.n.toNat+col p actual,hi⟩ (historyAccumulator history)
    ⟨2,4*(outputCell p thread hr hc).val+j.val⟩ value hphysical
  have hoff:=congrArg PhysicalByte.offset hbyte
  have hactual : actual=thread := by
    apply output_cell_injective p actual thread hcol hc
    have hj:=j.isLt
    have hk:=k.isLt
    change 4*(row p thread*p.n.toNat+col p thread)+j.val=
      4*(row p actual*p.n.toNat+col p actual)+k.val at hoff
    omega
  subst actual
  have hkj : k=j := by
    apply Fin.ext
    change 4*(row p thread*p.n.toNat+col p thread)+j.val=
      4*(row p thread*p.n.toNat+col p thread)+k.val at hoff
    omega
  subst k
  constructor
  · apply hw.programPoints other id ⟨(geometry p).threadId thread,34+9*p.k.toNat,0,0⟩
    · change (w.graph e).programPoint other=_
      simp [ConsistencyWitness.graph,ExecutionGraph.programPoint,hevent,hk,outputEvent,
        Event.programPoint,EventOrigin.programPoint]
    · simp [ExecutionGraph.programPoint,hid,outputEvent,Event.programPoint,EventOrigin.programPoint]
  · simpa only [hproduct,outputProduct] using hvalue

#print axioms consistent_thread_active_data
#print axioms consistent_output_event

#print axioms consistent_output_write_unique


end
end ScalarMatmul.NativeFrame
