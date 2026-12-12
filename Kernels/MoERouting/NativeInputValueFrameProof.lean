import Kernels.MoERouting.NativeInputSupportFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem complete_input_events_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (hd : d.valid p thread)
    (hfinal : e.execution.finalState thread=d.final p thread)
    (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active left right read0 read1 write) :
    (∃ id,(e.toGraph rf co sc).event? id=some (inputEvent p thread 13 read0)) ∧
    (∃ id,(e.toGraph rf co sc).event? id=some (inputEvent p thread 15 read1)) := by
  have members : inputEvent p thread 13 read0∈e.execution.threadEvents thread ∧
      inputEvent p thread 15 read1∈e.execution.threadEvents thread := by
    change _∈(e.execution.finalState thread).events ∧ _∈(e.execution.finalState thread).events
    rw [hfinal,final_events p thread d hd]
    simp [ThreadData.events,ho]
  constructor
  · exact List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial score0 score1 pre larger extension e _
      ((e.execution.event_mem _).mpr ⟨thread,members.1⟩))
  · exact List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial score0 score1 pre larger extension e _
      ((e.execution.event_mem _).mpr ⟨thread,members.2⟩))

theorem consistent_score_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p))
    (buffer : Buffer) (notOutput : allocation buffer≠2) (input : Fin p.n.toNat → ℝ)
    (inputBytes : ∀ i : Fin p.n.toNat,∀ j : Fin 4,
      initial ⟨allocation buffer,4*i.val+j.val⟩=realBytes .f32 (input i) j)
    (i : Fin p.n.toNat) (value : ℝ) (clock : Nat)
    (eventExists : ∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ∃ id,(e.toGraph rf co sc).event? id=some
        (inputEvent p thread clock (bufferAccess p buffer i (realBytes .f32 value) (pre.noWrap buffer)))) :
    value=input i := by
  obtain ⟨w,hw⟩:=consistent.witness
  have noMixed:=complete_no_mixed_size_race p profile initial score0 score1 pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws noMixed
  obtain ⟨id,hid⟩:=eventExists w.rf w.co w.sc
  change e.events[id]?=some (inputEvent p thread clock
    (bufferAccess p buffer i (realBytes .f32 value) (pre.noWrap buffer))) at hid
  have reads (j : Fin 4) : (w.graph e).toByteGraph.reads id
      ⟨allocation buffer,4*i.val+j.val⟩ (realBytes .f32 value j) := by
    let access:=bufferAccess p buffer i (realBytes .f32 value) (pre.noWrap buffer)
    refine ⟨inputOperation p thread access,?_,access,rfl,
      access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
      extended_buffer_byte_resolves p initial score0 score1 pre larger extension buffer i (realBytes .f32 value) j⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid];rfl
  apply represented_real_unique .f32 (realBytes .f32 value) value (input i)
  · exact realBytes_represents _ _
  · intro j
    have untainted:=consistent_input_untainted p profile initial score0 score1 pre larger extension e consistent complete
      w.rf w.co w.sc (w.cause e) (allocation buffer) (4*i.val+j.val) id notOutput
    have bytes:=ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
      laws.sources laws.values id ⟨allocation buffer,4*i.val+j.val⟩ (realBytes .f32 value j)
      (reads j) untainted
      (fun write written=>consistent_input_unwritten p profile initial score0 score1 pre larger extension e consistent complete
        w.rf w.co w.sc (allocation buffer) (4*i.val+j.val) write notOutput written)
    exact bytes.trans (inputBytes i j)

theorem consistent_input_values (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e)
    (complete : e.execution.Complete) (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (hd : d.valid p thread) (ha : d.launchAndQueries p (e.execution.oracle thread))
    (hfinal : e.execution.finalState thread=d.final p thread)
    (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte)
    (ho : d.outcome=.active left right read0 read1 write) :
    ∃ hi : index p thread<p.n.toNat,
      left=score0 ⟨index p thread,hi⟩ ∧ right=score1 ⟨index p thread,hi⟩ := by
  obtain ⟨hi,hr0,hr1,hw⟩:=consistent_active_accesses p profile initial score0 score1 pre larger extension e consistent complete
    thread d hd ha left right read0 read1 write ho
  refine ⟨hi,?_,?_⟩
  · apply consistent_score_read p profile initial score0 score1 pre larger extension e consistent complete thread
      .score0 (by decide) score0 pre.input0 ⟨index p thread,hi⟩ left 13
    intro rf co sc
    obtain ⟨id,event⟩:=(complete_input_events_for_data p profile initial score0 score1 pre larger extension e rf co sc thread d hd hfinal
      left right read0 read1 write ho).1
    exact ⟨id,by simpa only [hr0] using event⟩
  · apply consistent_score_read p profile initial score0 score1 pre larger extension e consistent complete thread
      .score1 (by decide) score1 pre.input1 ⟨index p thread,hi⟩ right 15
    intro rf co sc
    obtain ⟨id,event⟩:=(complete_input_events_for_data p profile initial score0 score1 pre larger extension e rf co sc thread d hd hfinal
      left right read0 read1 write ho).2
    exact ⟨id,by simpa only [hr1] using event⟩

#print axioms complete_input_events_for_data
#print axioms consistent_score_read
#print axioms consistent_input_values
end MoERouting.NativeFrame
