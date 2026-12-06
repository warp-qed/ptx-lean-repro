import Kernels.MoEExperts.DispatchProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768
abbrev Buffer := Fin 6
def bufferIndex (buffer : Buffer) : MoEPipeline.Buffer := ⟨2+buffer.val,by omega⟩
def bufferPointer (p : Params) (buffer : Buffer) : BitVec 64 := p.arena.pointer (bufferIndex buffer)
def elements (p : Params) (buffer : Buffer) : Nat :=
  match buffer.val with
  | 0=>p.arena.n.toNat
  | 1=>p.arena.n.toNat*p.arena.d.toNat
  | 2 | 3=>p.arena.d.toNat*p.arena.h.toNat
  | _=>p.arena.n.toNat*p.arena.h.toNat
def allocation (buffer : Buffer) : Nat := if buffer.val=0 then 2 else 3+buffer.val

theorem buffer_byte_length (p : Params) (buffer : Buffer) :
    p.arena.byteLength (bufferIndex buffer)=4*elements p buffer := by
  fin_cases buffer <;> simp [bufferIndex,MoEPipeline.Arena.byteLength,elements,Nat.mul_assoc]
theorem buffer_allocation (buffer : Buffer) :
    MoEPipeline.allocation (bufferIndex buffer)=allocation buffer := by
  fin_cases buffer <;> decide
theorem buffer_no_wrap (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (buffer : Buffer) : (bufferPointer p buffer).toNat+4*elements p buffer≤2^64 := by
  simpa only [bufferPointer,buffer_byte_length] using pre.arenaValid.noWrap (bufferIndex buffer)

def elementAddress (p : Params) (buffer : Buffer) (i : Nat) : BitVec 64 :=
  bufferPointer p buffer+BitVec.ofNat 64 (4*i)
theorem element_address_nat (p : Params) (buffer : Buffer) (i : Fin (elements p buffer))
    (nowrap : (bufferPointer p buffer).toNat+4*elements p buffer≤2^64) :
    (elementAddress p buffer i.val).toNat=(bufferPointer p buffer).toNat+4*i.val := by
  have hi:=i.isLt
  have offset : 4*i.val<2^64:=by omega
  have sum : (bufferPointer p buffer).toNat+4*i.val<2^64:=by omega
  simp only [elementAddress,BitVec.toNat_add,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt offset,Nat.mod_eq_of_lt sum]
def bufferAccess (p : Params) (buffer : Buffer) (i : Fin (elements p buffer))
    (bytes : Fin 4 → SymbolicByte)
    (nowrap : (bufferPointer p buffer).toNat+4*elements p buffer≤2^64) : MemoryAccess SymbolicByte :=
  ⟨⟨.global p.launch.device,elementAddress p buffer i.val,4,by decide,by
    rw [element_address_nat p buffer i nowrap];have hi:=i.isLt;omega⟩,bytes⟩

theorem pre_buffer_layout (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (buffer : Buffer) (delta : Nat) (bound : delta<4*elements p buffer) :
    (memory p).layout ⟨.global p.launch.device,BitVec.ofNat 64 ((bufferPointer p buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ := by
  have h:=p.arena.layout_buffer_byte pre.arenaValid (bufferIndex buffer) delta
    (by rw [buffer_byte_length];exact bound)
  simpa only [memory,bufferPointer,pre.sameDevice,buffer_allocation] using h

theorem buffer_byte_resolves (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (buffer : Buffer) (i : Fin (elements p buffer)) (bytes : Fin 4 → SymbolicByte) (j : Fin 4) :
    (memory p).layout ((bufferAccess p buffer i bytes (buffer_no_wrap p initial routes inputs weights pre buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ := by
  simp only [bufferAccess,Footprint.byteAt]
  rw [element_address_nat p buffer i (buffer_no_wrap p initial routes inputs weights pre buffer)]
  simpa only [Nat.add_assoc] using pre_buffer_layout p initial routes inputs weights pre buffer (4*i.val+j.val)
    (by have hi:=i.isLt;have hj:=j.isLt;omega)

theorem buffer_access_valid (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin (elements p buffer))
    (bytes : Fin 4 → SymbolicByte) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (elementAddress p buffer i.val) ⟨4,by decide,bytes⟩ 4=
      .ok (bufferAccess p buffer i bytes (buffer_no_wrap p initial routes inputs weights pre buffer)) := by
  have positive : 0<p.arena.byteLength (bufferIndex buffer):=by
    rw [buffer_byte_length];have hi:=i.isLt;omega
  have aligned : (bufferPointer p buffer).toNat%4=0:=pre.arenaValid.aligned _ positive
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p) ((geometry p).threadId thread) .global
    (elementAddress p buffer i.val) _ 4 ⟨.global p.launch.device,elementAddress p buffer i.val⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      geometry,LaunchGeometry.threadId]
  · decide
  · rw [element_address_nat p buffer i (buffer_no_wrap p initial routes inputs weights pre buffer)]
    simp [Nat.add_mod,aligned]
  · change (elementAddress p buffer i.val).toNat%4=0
    rw [element_address_nat p buffer i (buffer_no_wrap p initial routes inputs weights pre buffer)]
    simp [Nat.add_mod,aligned]
  · intro j
    have hj : j.val<4:=j.isLt
    have mod : j.val%18446744073709551616=j.val:=Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,BitVec.add_def,mod]
  · intro j
    change ((memory p).layout ((bufferAccess p buffer i bytes
      (buffer_no_wrap p initial routes inputs weights pre buffer)).footprint.byteAt j)).isSome=true
    rw [buffer_byte_resolves p initial routes inputs weights pre buffer i bytes j];rfl

theorem buffer_access_physical (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (buffer : Buffer) (i : Fin (elements p buffer)) (bytes : Fin 4 → SymbolicByte)
    (byte : PhysicalByte) (value : SymbolicByte)
    (h : (bufferAccess p buffer i bytes (buffer_no_wrap p initial routes inputs weights pre buffer)).atPhysical
      (memory p).layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=bytes j := by
  obtain ⟨j,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have resolved:=buffer_byte_resolves p initial routes inputs weights pre buffer i bytes j
  exact ⟨j,Option.some.inj (hl.symm.trans resolved),hv.symm⟩

#print axioms buffer_byte_length
#print axioms buffer_allocation
#print axioms buffer_no_wrap
#print axioms element_address_nat
#print axioms pre_buffer_layout
#print axioms buffer_byte_resolves
#print axioms buffer_access_valid
#print axioms buffer_access_physical
end MoEExperts
