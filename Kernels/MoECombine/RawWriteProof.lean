import Kernels.MoECombine.RawTraceProof
import Kernels.MoECombine.ActiveAccessProof

namespace MoECombine.HistoryTrace
open PTX.Model
set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

/-- Proof-side static address facts already present in the original Pre.
This record is not part of KernelLaunch,Pre,Consistent or source admission;
the pipeline derives it from its original Config.Valid. No data values or
local consistency are required to identify actual write regions. -/
structure AddressFacts (p : Params) : Prop where
  arenaValid : p.arena.Valid
  columnNoWrap : p.grid.x*p.block.x≤2^32
  rowNoWrap : p.grid.y*p.block.y≤2^32
  sameDevice : p.launch.device=p.arena.device

theorem address_buffer_no_wrap (p : Params) (facts : AddressFacts p)
    (buffer : Buffer) : (bufferPointer p buffer).toNat+4*elements p≤2^64 := by
  simpa only [bufferPointer,buffer_byte_length] using facts.arenaValid.noWrap (bufferIndex buffer)

theorem address_buffer_layout (p : Params) (facts : AddressFacts p)
    (buffer : Buffer) (delta : Nat) (bound : delta<4*elements p) :
    (memory p).layout ⟨.global p.launch.device,BitVec.ofNat 64 ((bufferPointer p buffer).toNat+delta)⟩=
      some ⟨allocation buffer,delta⟩ := by
  have h:=p.arena.layout_buffer_byte facts.arenaValid (bufferIndex buffer) delta
    (by rw [buffer_byte_length];exact bound)
  simpa only [memory,bufferPointer,facts.sameDevice,buffer_allocation] using h

theorem address_buffer_byte_resolves (p : Params) (facts : AddressFacts p)
    (buffer : Buffer) (i : Fin (elements p)) (bytes : Fin 4 → SymbolicByte) (j : Fin 4) :
    (memory p).layout ((bufferAccess p buffer i bytes (address_buffer_no_wrap p facts buffer)).footprint.byteAt j)=
      some ⟨allocation buffer,4*i.val+j.val⟩ := by
  simp only [bufferAccess,Footprint.byteAt]
  rw [element_address_nat p buffer i (address_buffer_no_wrap p facts buffer)]
  simpa only [Nat.add_assoc] using address_buffer_layout p facts buffer (4*i.val+j.val)
    (by have hi:=i.isLt;have hj:=j.isLt;omega)

theorem address_buffer_access_physical (p : Params) (facts : AddressFacts p)
    (buffer : Buffer) (i : Fin (elements p)) (bytes : Fin 4 → SymbolicByte)
    (byte : PhysicalByte) (value : SymbolicByte)
    (h : (bufferAccess p buffer i bytes (address_buffer_no_wrap p facts buffer)).atPhysical
      (memory p).layout byte value) :
    ∃ j : Fin 4,byte=⟨allocation buffer,4*i.val+j.val⟩ ∧ value=bytes j := by
  obtain ⟨j,hl,hv⟩:=(MemoryAccess.atPhysical_iff_index _ _ _ _).mp h
  have resolved:=address_buffer_byte_resolves p facts buffer i bytes j
  exact ⟨j,Option.some.inj (hl.symm.trans resolved),hv.symm⟩

theorem address_active_cell_lt (p : Params) (facts : AddressFacts p)
    (thread : ThreadCoord (geometry p))
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false) :
    row p thread*p.arena.h.toNat+col p thread<elements p := by
  exact matrix_cell_lt (active_row_lt p thread facts.rowNoWrap activeRow)
    (active_col_lt p thread facts.columnNoWrap activeCol)

theorem address_buffer_access_valid (p : Params) (facts : AddressFacts p)
    (thread : ThreadCoord (geometry p)) (buffer : Buffer) (i : Fin (elements p))
    (bytes : Fin 4 → SymbolicByte) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (elementAddress p buffer i.val) ⟨4,by decide,bytes⟩ 4=
      .ok (bufferAccess p buffer i bytes (address_buffer_no_wrap p facts buffer)) := by
  have positive : 0<p.arena.byteLength (bufferIndex buffer):=by
    rw [buffer_byte_length];have hi:=i.isLt;omega
  have aligned : (bufferPointer p buffer).toNat%4=0:=facts.arenaValid.aligned _ positive
  apply MachineState.makeMemoryAccess_of_valid (hinput := by rfl) (memory p) ((geometry p).threadId thread) .global
    (elementAddress p buffer i.val) _ 4 ⟨.global p.launch.device,elementAddress p buffer i.val⟩
  · simp [memory,AddressModel.resolve,AddressModel.directTarget,AddressWidths.forSpace,truncate64,
      geometry,LaunchGeometry.threadId]
  · decide
  · rw [element_address_nat p buffer i (address_buffer_no_wrap p facts buffer)]
    simp [Nat.add_mod,aligned]
  · change (elementAddress p buffer i.val).toNat%4=0
    rw [element_address_nat p buffer i (address_buffer_no_wrap p facts buffer)]
    simp [Nat.add_mod,aligned]
  · intro j
    have hj : j.val<4:=j.isLt
    have mod : j.val%18446744073709551616=j.val:=Nat.mod_eq_of_lt (by omega)
    simp [memory,AddressModel.footprintMatches,AddressModel.resolve,AddressModel.directTarget,
      AddressWidths.forSpace,truncate64,geometry,LaunchGeometry.threadId,Footprint.byteAt,BitVec.add_def,mod]
  · intro j
    change ((memory p).layout ((bufferAccess p buffer i bytes
      (address_buffer_no_wrap p facts buffer)).footprint.byteAt j)).isSome=true
    rw [address_buffer_byte_resolves p facts buffer i bytes j];rfl

theorem address_valid_active_accesses (p : Params) (facts : AddressFacts p)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (valid : d.valid p thread)
    (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte)
    (kind : d.outcome=.active left right readA readB write) :
    ∃ (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
      (hi : row p thread*p.arena.h.toNat+col p thread<elements p),
      readA=bufferAccess p 0 ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
        (realBytes .f32 left) (address_buffer_no_wrap p facts 0) ∧
      readB=bufferAccess p 1 ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
        (realBytes .f32 right) (address_buffer_no_wrap p facts 1) ∧
      write=bufferAccess p 2 ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
        (realBytes .f32 (left+right)) (address_buffer_no_wrap p facts 2) := by
  have facts:=valid.2
  rw [kind] at facts
  obtain ⟨activeRow,activeCol,accessA,accessB,accessW⟩:=facts
  have hr:=active_row_lt p thread facts.rowNoWrap activeRow
  have hc:=active_col_lt p thread facts.columnNoWrap activeCol
  have hi:=address_active_cell_lt p facts thread activeRow activeCol
  refine ⟨hr,hc,hi,?_,?_,?_⟩
  · have actual:=address_buffer_access_valid p facts thread 0
      ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 left)
    rw [←data_pointer_closed p thread 0 facts.rowNoWrap facts.columnNoWrap] at actual
    exact Except.ok.inj (accessA.symm.trans actual)
  · have actual:=address_buffer_access_valid p facts thread 1
      ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 right)
    rw [←data_pointer_closed p thread 1 facts.rowNoWrap facts.columnNoWrap] at actual
    exact Except.ok.inj (accessB.symm.trans actual)
  · have actual:=address_buffer_access_valid p facts thread 2
      ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 (left+right))
    rw [←data_pointer_closed p thread 2 facts.rowNoWrap facts.columnNoWrap] at actual
    exact Except.ok.inj (accessW.symm.trans actual)

theorem address_writes_only_output (p : Params) (facts : AddressFacts p) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=9 := by
  obtain ⟨thread,d,left,right,readA,readB,write,valid,answers,kind,final,event,actual,physical⟩:=
    completed_write_global_access p profile initial e complete rf co sc id byte value written
  obtain ⟨hr,hc,hi,ha,hb,hw⟩:=address_valid_active_accesses p facts thread d valid
    left right readA readB write kind
  rw [hw] at physical
  obtain ⟨j,equal,_⟩:=address_buffer_access_physical p facts 2
    ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 (left+right)) byte value physical
  rw [equal]
  rfl

#print axioms address_buffer_no_wrap
#print axioms address_buffer_layout
#print axioms address_buffer_byte_resolves
#print axioms address_buffer_access_physical
#print axioms address_active_cell_lt
#print axioms address_buffer_access_valid
#print axioms address_valid_active_accesses
#print axioms address_writes_only_output
end MoECombine.HistoryTrace
