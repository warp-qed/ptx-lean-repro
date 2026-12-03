import Kernels.MoEExperts.ActiveAccessProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem consistent_read_bytes (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer)
    (notE0 : allocation buffer≠7) (notE1 : allocation buffer≠8)
    (i : Fin (elements p buffer)) (bytes : Fin 4 → SymbolicByte) (clock : Nat)
    (eventExists : ∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ∃ id,(e.toGraph rf co sc).event? id=some
        (inputEvent p thread clock (bufferAccess p buffer i bytes
          (buffer_no_wrap p initial routes inputs weights pre buffer)))) :
    ∀ j : Fin 4,bytes j=initial ⟨allocation buffer,4*i.val+j.val⟩:=by
  obtain ⟨w,hw⟩:=consistent.witness
  have noMixed:=complete_no_mixed_size_race p profile initial e complete w.rf w.co w.sc w.barriers w.mbarriers
  have laws:=hw.enabled_memory_laws noMixed
  obtain ⟨id,hid⟩:=eventExists w.rf w.co w.sc
  change e.events[id]?=some (inputEvent p thread clock (bufferAccess p buffer i bytes
    (buffer_no_wrap p initial routes inputs weights pre buffer))) at hid
  intro j
  have reads : (w.graph e).toByteGraph.reads id ⟨allocation buffer,4*i.val+j.val⟩ (bytes j):=by
    let access:=bufferAccess p buffer i bytes (buffer_no_wrap p initial routes inputs weights pre buffer)
    refine ⟨⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some access,none⟩,
      ?_,access,rfl,access.footprint.byteAt j,MemoryAccess.atAddress_byteAt access j,
      buffer_byte_resolves p initial routes inputs weights pre buffer i bytes j⟩
    change e.events[id]?.bind Event.memory?=_
    rw [hid];rfl
  have untainted:=consistent_input_untainted p profile initial routes inputs weights pre e consistent complete
    w.rf w.co w.sc (w.cause e) (allocation buffer) (4*i.val+j.val) id notE0 notE1
  exact ByteGraph.observer_value_of_no_write (w.graph e).toByteGraph (w.graph e).po (w.cause e)
    laws.sources laws.values id ⟨allocation buffer,4*i.val+j.val⟩ (bytes j) reads untainted
    (fun write written proof=>consistent_input_unwritten p profile initial routes inputs weights pre e consistent complete
      w.rf w.co w.sc (allocation buffer) (4*i.val+j.val) write notE0 notE1 written proof)

theorem consistent_scalar_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer)
    (notE0 : allocation buffer≠7) (notE1 : allocation buffer≠8)
    (i : Fin (elements p buffer)) (value expected : ℝ) (clock : Nat)
    (initialBytes : ∀ j : Fin 4,initial ⟨allocation buffer,4*i.val+j.val⟩=realBytes .f32 expected j)
    (eventExists : ∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ∃ id,(e.toGraph rf co sc).event? id=some
        (inputEvent p thread clock (bufferAccess p buffer i (realBytes .f32 value)
          (buffer_no_wrap p initial routes inputs weights pre buffer)))) :
    value=expected:=by
  have bytes:=consistent_read_bytes p profile initial routes inputs weights pre e consistent complete thread buffer
    notE0 notE1 i (realBytes .f32 value) clock eventExists
  exact represented_real_unique .f32 (realBytes .f32 value) value expected
    (realBytes_represents _ _) (fun j=>(bytes j).trans (initialBytes j))

theorem consistent_integer_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer)
    (notE0 : allocation buffer≠7) (notE1 : allocation buffer≠8)
    (i : Fin (elements p buffer)) (value expected : BitVec 32) (clock : Nat)
    (initialBytes : ∀ j : Fin 4,initial ⟨allocation buffer,4*i.val+j.val⟩=integerBytes 4 expected j)
    (eventExists : ∀ (rf : PhysicalByte → WriteSource → Nat → Prop)
      (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat),
      ∃ id,(e.toGraph rf co sc).event? id=some
        (inputEvent p thread clock (bufferAccess p buffer i (integerBytes 4 value)
          (buffer_no_wrap p initial routes inputs weights pre buffer)))) :
    value=expected:=by
  have bytes:=consistent_read_bytes p profile initial routes inputs weights pre e consistent complete thread buffer
    notE0 notE1 i (integerBytes 4 value) clock eventExists
  exact integerBytes_injective 4 value expected (fun j=>(bytes j).trans (initialBytes j))

#print axioms consistent_read_bytes
#print axioms consistent_scalar_read
#print axioms consistent_integer_read
end MoEExperts
