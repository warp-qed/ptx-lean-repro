import Kernels.MoECombine.MemoryEventsProof
namespace MoECombine
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem valid_active_accesses (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (thread : ThreadCoord (geometry p)) (d : ThreadData) (valid : d.valid p thread)
    (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte)
    (kind : d.outcome=.active left right readA readB write) :
    ∃ (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
      (hi : row p thread*p.arena.h.toNat+col p thread<elements p),
      readA=bufferAccess p 0 ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
        (realBytes .f32 left) (buffer_no_wrap p initial first second pre 0) ∧
      readB=bufferAccess p 1 ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
        (realBytes .f32 right) (buffer_no_wrap p initial first second pre 1) ∧
      write=bufferAccess p 2 ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
        (realBytes .f32 (left+right)) (buffer_no_wrap p initial first second pre 2) := by
  have facts:=valid.2
  rw [kind] at facts
  obtain ⟨activeRow,activeCol,accessA,accessB,accessW⟩:=facts
  have hr:=active_row_lt p thread pre.rowNoWrap activeRow
  have hc:=active_col_lt p thread pre.columnNoWrap activeCol
  have hi:=active_cell_lt p initial first second pre thread activeRow activeCol
  refine ⟨hr,hc,hi,?_,?_,?_⟩
  · have actual:=buffer_access_valid p initial first second pre thread 0
      ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 left)
    rw [←data_pointer_closed p thread 0 pre.rowNoWrap pre.columnNoWrap] at actual
    exact Except.ok.inj (accessA.symm.trans actual)
  · have actual:=buffer_access_valid p initial first second pre thread 1
      ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 right)
    rw [←data_pointer_closed p thread 1 pre.rowNoWrap pre.columnNoWrap] at actual
    exact Except.ok.inj (accessB.symm.trans actual)
  · have actual:=buffer_access_valid p initial first second pre thread 2
      ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 (left+right))
    rw [←data_pointer_closed p thread 2 pre.rowNoWrap pre.columnNoWrap] at actual
    exact Except.ok.inj (accessW.symm.trans actual)

theorem consistent_writes_only_output (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (e.toGraph rf co sc).toByteGraph.writes id byte value) : byte.allocation=9 := by
  obtain ⟨thread,d,left,right,readA,readB,write,valid,answers,kind,final,event,actual,physical⟩:=
    complete_write_global_access p profile initial first second pre e consistent complete rf co sc id byte value written
  obtain ⟨hr,hc,hi,ha,hb,hw⟩:=valid_active_accesses p initial first second pre thread d valid
    left right readA readB write kind
  rw [hw] at physical
  obtain ⟨j,equal,_⟩:=buffer_access_physical p initial first second pre 2
    ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 (left+right)) byte value physical
  rw [equal]
  rfl

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (alloc offset id : Nat) (notOutput : alloc≠9) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨alloc,offset⟩ value := by
  intro written
  exact notOutput (consistent_writes_only_output p profile initial first second pre e consistent complete
    rf co sc id ⟨alloc,offset⟩ value written)

theorem consistent_input_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (alloc offset id : Nat) (notOutput : alloc≠9) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨alloc,offset⟩ := by
  rintro (⟨w,v,hw,_,_⟩ | ⟨w,z,v,u,hw,_,_,_⟩)
  · exact consistent_input_unwritten p profile initial first second pre e consistent complete
      rf co sc alloc offset w notOutput v hw
  · exact consistent_input_unwritten p profile initial first second pre e consistent complete
      rf co sc alloc offset w notOutput v hw

#print axioms valid_active_accesses
#print axioms consistent_writes_only_output
#print axioms consistent_input_unwritten
#print axioms consistent_input_untainted
end MoECombine
