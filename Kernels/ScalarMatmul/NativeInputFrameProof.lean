import Kernels.ScalarMatmul.NativeDataAccessFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem consistent_read_initial_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (buffer : Buffer) (hbuffer : allocation buffer≠2) (i : Fin (p.elements buffer))
    (x : ℝ) (id point : Nat)
    (hid : e.events[id]?=some (inputEvent p thread point (bufferAccess p buffer i x (pre.noWrap buffer)))) :
    ∀ j : Fin 4,realBytes .f32 x j=initial ⟨allocation buffer,4*i.val+j.val⟩ := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial a b pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  have hreads (j : Fin 4) : (w.graph e).toByteGraph.reads id
      ⟨allocation buffer,4*i.val+j.val⟩ (realBytes .f32 x j) := by
    let access:=bufferAccess p buffer i x (pre.noWrap buffer)
    refine ⟨inputOperation p thread access,?_,access,rfl,
      access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
      buffer_byte_resolves p initial a b pre larger extension buffer i x j⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid];rfl
  intro j
  have huntainted:=consistent_input_untainted p profile initial a b pre larger extension e consistent complete
    w.rf w.co w.sc (w.cause e) (allocation buffer) hbuffer (4*i.val+j.val) id
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨allocation buffer,4*i.val+j.val⟩ (realBytes .f32 x j)
    (hreads j) huntainted
    (fun write written=>consistent_input_unwritten p profile initial a b pre larger extension e consistent complete
      w.rf w.co w.sc (allocation buffer) hbuffer (4*i.val+j.val) write written)

theorem consistent_input_a_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (r : Fin p.m.toNat) (j : Fin p.k.toNat) (x : ℝ) (id point : Nat)
    (hi : r.val*p.k.toNat+j.val<p.elements .a)
    (hid : e.events[id]?=some (inputEvent p thread point
      (bufferAccess p .a ⟨r.val*p.k.toNat+j.val,hi⟩ x (pre.noWrap .a)))) :
    x=a r j := by
  have hbytes:=consistent_read_initial_bytes p profile initial a b pre larger extension e consistent complete thread
    .a (by decide) ⟨r.val*p.k.toNat+j.val,hi⟩ x id point hid
  apply represented_real_unique .f32 (realBytes .f32 x) x (a r j)
  · exact realBytes_represents _ _
  · intro byte
    have hbound : 4*(r.val*p.k.toNat+j.val)+byte.val<4*(p.m.toNat*p.k.toNat) := by
      have hb : byte.val<4 :=byte.isLt
      change r.val*p.k.toNat+j.val<p.m.toNat*p.k.toNat at hi
      omega
    exact (hbytes byte).trans ((pre.inputA ⟨_,hbound⟩).trans
      (matrix_byte_at_cell p.m.toNat p.k.toNat a r j byte hbound))

theorem consistent_input_b_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (j : Fin p.k.toNat) (c : Fin p.n.toNat) (x : ℝ) (id point : Nat)
    (hi : j.val*p.n.toNat+c.val<p.elements .b)
    (hid : e.events[id]?=some (inputEvent p thread point
      (bufferAccess p .b ⟨j.val*p.n.toNat+c.val,hi⟩ x (pre.noWrap .b)))) :
    x=b j c := by
  have hbytes:=consistent_read_initial_bytes p profile initial a b pre larger extension e consistent complete thread
    .b (by decide) ⟨j.val*p.n.toNat+c.val,hi⟩ x id point hid
  apply represented_real_unique .f32 (realBytes .f32 x) x (b j c)
  · exact realBytes_represents _ _
  · intro byte
    have hbound : 4*(j.val*p.n.toNat+c.val)+byte.val<4*(p.k.toNat*p.n.toNat) := by
      have hb : byte.val<4 :=byte.isLt
      change j.val*p.n.toNat+c.val<p.k.toNat*p.n.toNat at hi
      omega
    exact (hbytes byte).trans ((pre.inputB ⟨_,hbound⟩).trans
      (matrix_byte_at_cell p.k.toNat p.n.toNat b j c byte hbound))

theorem complete_history_event_in_observed (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.Valid p thread (e.execution.oracle thread)) (hfinal : e.execution.finalState thread=d.finalState p thread)
    (history : List IterationData) (write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active history write) (event : Event SymbolicByte)
    (hmem : event∈historyEvents p thread 28 history) :
    ∃ id : Nat,e.events[id]?=some event := by
  have ht : event∈e.execution.threadEvents thread := by
    change _∈(e.execution.finalState thread).events
    rw [hfinal,thread_data_events d p thread (e.execution.oracle thread) hd]
    simp only [ThreadData.events,ho,List.mem_append]
    exact Or.inr (Or.inl hmem)
  have he:=raw_event_in_observed p profile initial a b pre larger extension e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  exact List.mem_iff_getElem?.mp he

#print axioms consistent_read_initial_bytes
#print axioms consistent_input_a_value
#print axioms consistent_input_b_value
#print axioms complete_history_event_in_observed


end
end ScalarMatmul.NativeFrame
