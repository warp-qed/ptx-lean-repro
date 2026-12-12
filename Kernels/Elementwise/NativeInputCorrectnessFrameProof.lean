import Kernels.Elementwise.NativeMemoryRegimeFrameProof

namespace Elementwise.NativeFrame
open PTX.Model
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem consistent_data_parameters (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (d : ThreadData) (valid : d.valid (initial:=initial) p thread)
    (sources : d.launchAndQueries (initial:=initial) p (e.execution.oracle thread)) :
    d.xptr=p.x ∧ d.yptr=p.y ∧ d.n=p.n ∧ d.alpha=alpha ∧ d.beta=beta :=
  data_parameters_of_sources p initial xs alpha beta pre thread d valid sources.1

theorem consistent_active_accesses (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (d : ThreadData) (valid : d.valid (initial:=initial) p thread)
    (sources : d.launchAndQueries (initial:=initial) p (e.execution.oracle thread))
    (x : ℝ) (read write : MemoryAccess SymbolicByte) (outcome : d.outcome=.active x read write) :
    ∃ inside : index p thread<p.n.toNat,
      read=bufferAccess p .x ⟨index p thread,inside⟩ x (pre.noWrap .x) ∧
      write=bufferAccess p .y ⟨index p thread,inside⟩ (alpha*x+beta) (pre.noWrap .y) :=
  actual_data_accesses p initial xs alpha beta pre thread d valid sources.1 x read write outcome

theorem extended_buffer_byte_resolves (p : Params) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (buffer : Buffer) (i : Fin p.n.toNat) (value : ℝ) (j : Fin 4) :
    larger.layout ((bufferAccess p buffer i value (pre.noWrap buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ :=
  extension.layout _ _ (buffer_byte_resolves p initial xs alpha beta pre buffer i value j)

theorem consistent_write_allocation (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (h : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=1 := by
  obtain ⟨thread,d,x,read,write,hd,ha,ho,hfinal,he,hwrite,hphysical⟩ :=
    complete_write_global_access p profile initial xs alpha beta pre larger extension e complete rf co sc id byte value h
  obtain ⟨hi,hr,hw⟩:=consistent_active_accesses p profile initial xs alpha beta pre larger extension e consistent complete
    thread d hd ha x read write ho
  rw [hw] at hphysical
  obtain ⟨j,hbyte,hvalue⟩:=buffer_physical p initial xs alpha beta pre larger extension .y
    ⟨index p thread,hi⟩ (alpha*x+beta) byte value hphysical
  exact congrArg PhysicalByte.allocation hbyte

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (offset id : Nat) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨0,offset⟩ value := by
  intro h
  have hb:=consistent_write_allocation p profile initial xs alpha beta pre larger extension e consistent complete
    rf co sc id ⟨0,offset⟩ value h
  cases hb

theorem consistent_input_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (offset id : Nat) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨0,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact consistent_input_unwritten p profile initial xs alpha beta pre larger extension e consistent complete rf co sc offset w v hw
  · exact consistent_input_unwritten p profile initial xs alpha beta pre larger extension e consistent complete rf co sc offset w v hw

theorem complete_input_event_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (hd : d.valid (initial:=initial) p thread)
    (hfinal : e.execution.finalState thread=d.final p thread)
    (x : ℝ) (read write : MemoryAccess SymbolicByte) (ho : d.outcome=.active x read write) :
    ∃ id,(e.toGraph rf co sc).event? id=some (inputEvent p thread read) := by
  have ht : inputEvent p thread read ∈ e.execution.threadEvents thread := by
    change _ ∈ (e.execution.finalState thread).events
    rw [hfinal,final_events p thread d hd]
    simp [ThreadData.events,ho]
  have he:=raw_event_in_observed p profile initial xs alpha beta pre larger extension e _
    ((e.execution.event_mem _).mpr ⟨thread,ht⟩)
  exact List.mem_iff_getElem?.mp he

theorem consistent_input_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid (initial:=initial) p thread) (ha : d.launchAndQueries (initial:=initial) p (e.execution.oracle thread))
    (hfinal : e.execution.finalState thread=d.final p thread)
    (x : ℝ) (read write : MemoryAccess SymbolicByte) (ho : d.outcome=.active x read write) :
    ∃ hi : index p thread<p.n.toNat,x=xs ⟨index p thread,hi⟩ := by
  obtain ⟨w,hw⟩:=consistent.witness
  have hnomixed:=complete_no_mixed_size_race p profile initial xs alpha beta pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws hnomixed
  obtain ⟨hi,hr,hwrite⟩:=consistent_active_accesses p profile initial xs alpha beta pre larger extension e consistent complete
    thread d hd ha x read write ho
  obtain ⟨id,hid⟩:=complete_input_event_for_data p profile initial xs alpha beta pre larger extension e w.rf w.co w.sc thread d hd hfinal x read write ho
  rw [hr] at hid
  change e.events[id]?=some (inputEvent p thread (bufferAccess p .x ⟨index p thread,hi⟩ x (pre.noWrap .x))) at hid
  have hreads (j : Fin 4) : (w.graph e).toByteGraph.reads id
      ⟨0,4*index p thread+j.val⟩ (realBytes .f32 x j) := by
    let access:=bufferAccess p .x ⟨index p thread,hi⟩ x (pre.noWrap .x)
    refine ⟨inputOperation p thread access,?_,access,rfl,
      access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
      extended_buffer_byte_resolves p initial xs alpha beta pre larger extension .x ⟨index p thread,hi⟩ x j⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid];rfl
  refine ⟨hi,?_⟩
  apply represented_real_unique .f32 (realBytes .f32 x) x (xs ⟨index p thread,hi⟩)
  · exact realBytes_represents _ _
  · intro j
    have huntainted:=consistent_input_untainted p profile initial xs alpha beta pre larger extension e consistent complete
      w.rf w.co w.sc (w.cause e) (4*index p thread+j.val) id
    have hvalue:=ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
      laws.sources laws.values id ⟨0,4*index p thread+j.val⟩ (realBytes .f32 x j)
      (hreads j) huntainted
      (fun write written=>consistent_input_unwritten p profile initial xs alpha beta pre larger extension e consistent complete
        w.rf w.co w.sc (4*index p thread+j.val) write written)
    exact hvalue.trans (pre.inputX ⟨index p thread,hi⟩ j)
#print axioms consistent_write_allocation
#print axioms consistent_input_value


#print axioms consistent_input_value
end Elementwise.NativeFrame
