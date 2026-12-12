import Kernels.MoECombine.NativeInputSupportFrameProof
namespace MoECombine.NativeFrame
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem input_events_for_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (valid : d.valid p thread)
    (final : e.execution.finalState thread=d.final p thread)
    (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte)
    (kind : d.outcome=.active left right readA readB write) :
    (∃ id,(e.toGraph rf co sc).event? id=some (inputEvent p thread 25 readA)) ∧
    (∃ id,(e.toGraph rf co sc).event? id=some (inputEvent p thread 26 readB)) := by
  have members : inputEvent p thread 25 readA∈e.execution.threadEvents thread ∧
      inputEvent p thread 26 readB∈e.execution.threadEvents thread := by
    change _∈(e.execution.finalState thread).events ∧ _∈(e.execution.finalState thread).events
    rw [final,final_events p thread d valid]
    simp [ThreadData.events,kind]
  constructor
  · exact List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial first second pre larger extension e _ ((e.execution.event_mem _).mpr ⟨thread,members.1⟩))
  · exact List.mem_iff_getElem?.mp (raw_event_in_observed p profile initial first second pre larger extension e _ ((e.execution.event_mem _).mpr ⟨thread,members.2⟩))

theorem consistent_scalar_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (notOutput : allocation buffer≠9)
    (i : Fin (elements p)) (value expected : ℝ) (clock : Nat)
    (inputBytes : ∀ j : Fin 4,initial ⟨allocation buffer,4*i.val+j.val⟩=realBytes .f32 expected j)
    (eventExists : ∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ∃ id,(e.toGraph rf co sc).event? id=some
        (inputEvent p thread clock (bufferAccess p buffer i (realBytes .f32 value)
          (buffer_no_wrap p initial first second pre buffer)))) :
    value=expected := by
  obtain ⟨w,hw⟩:=consistent.witness
  have noMixed:=complete_no_mixed_size_race p profile initial first second pre larger extension e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws noMixed
  obtain ⟨id,hid⟩:=eventExists w.rf w.co w.sc
  change e.events[id]?=some (inputEvent p thread clock (bufferAccess p buffer i
    (realBytes .f32 value) (buffer_no_wrap p initial first second pre buffer))) at hid
  have reads (j : Fin 4) : (w.graph e).toByteGraph.reads id
      ⟨allocation buffer,4*i.val+j.val⟩ (realBytes .f32 value j) := by
    let access:=bufferAccess p buffer i (realBytes .f32 value) (buffer_no_wrap p initial first second pre buffer)
    refine ⟨inputOperation p thread access,?_,access,rfl,access.footprint.byteAt j,
      MemoryAccess.atAddress_byteAt access j,extended_buffer_byte_resolves p initial first second pre larger extension buffer i
        (realBytes .f32 value) j⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid];rfl
  apply represented_real_unique .f32 (realBytes .f32 value) value expected
  · exact realBytes_represents _ _
  · intro j
    have untainted:=consistent_input_untainted p profile initial first second pre larger extension e consistent complete
      w.rf w.co w.sc (w.cause e) (allocation buffer) (4*i.val+j.val) id notOutput
    have bytes:=ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
      laws.sources laws.values id ⟨allocation buffer,4*i.val+j.val⟩ (realBytes .f32 value j)
      (reads j) untainted
      (fun write written proof=>consistent_input_unwritten p profile initial first second pre larger extension e consistent complete
        w.rf w.co w.sc (allocation buffer) (4*i.val+j.val) write notOutput written proof)
    exact bytes.trans (inputBytes j)

theorem consistent_input_values (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (valid : d.valid p thread)
    (final : e.execution.finalState thread=d.final p thread)
    (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte)
    (kind : d.outcome=.active left right readA readB write) :
    ∃ (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat),
      left=first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ ∧
      right=second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩ := by
  obtain ⟨hr,hc,hi,ha,hb,hw⟩:=valid_active_accesses p initial first second pre thread d valid
    left right readA readB write kind
  refine ⟨hr,hc,?_,?_⟩
  · apply consistent_scalar_read p profile initial first second pre larger extension e consistent complete thread 0
      (by decide) ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ left
      (first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) 25
    · exact pre.first ⟨row p thread,hr⟩ ⟨col p thread,hc⟩
    · intro rf co sc
      obtain ⟨id,event⟩:=(input_events_for_data p profile initial first second pre larger extension e rf co sc thread d valid final
        left right readA readB write kind).1
      exact ⟨id,by simpa only [ha] using event⟩
  · apply consistent_scalar_read p profile initial first second pre larger extension e consistent complete thread 1
      (by decide) ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ right
      (second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩) 26
    · exact pre.second ⟨row p thread,hr⟩ ⟨col p thread,hc⟩
    · intro rf co sc
      obtain ⟨id,event⟩:=(input_events_for_data p profile initial first second pre larger extension e rf co sc thread d valid final
        left right readA readB write kind).2
      exact ⟨id,by simpa only [hb] using event⟩

#print axioms input_events_for_data
#print axioms consistent_scalar_read
#print axioms consistent_input_values
end MoECombine.NativeFrame
