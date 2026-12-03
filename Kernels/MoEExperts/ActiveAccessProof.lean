import Kernels.MoEExperts.MemoryEventsProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem valid_output_access (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (thread : ThreadCoord (geometry p)) (acc : ℝ) (write : MemoryAccess SymbolicByte)
    (activeRow : rowInactive p thread p.arena.n=false) (activeCol : colInactive p thread p.arena.h=false)
    (actual : MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
      ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok write) :
    ∃ hi : row p thread*p.arena.h.toNat+col p thread<elements p (outputBuffer p thread pre.expertGrids),
      write=bufferAccess p (outputBuffer p thread pre.expertGrids)
        ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 acc)
        (buffer_no_wrap p initial routes inputs weights pre (outputBuffer p thread pre.expertGrids)):=by
  have hi : row p thread*p.arena.h.toNat+col p thread<elements p (outputBuffer p thread pre.expertGrids):=by
    rw [output_buffer_elements]
    exact active_output_cell_lt p thread pre.rowNoWrap pre.columnNoWrap activeRow activeCol
  have valid:=buffer_access_valid p initial routes inputs weights pre thread (outputBuffer p thread pre.expertGrids)
    ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩ (realBytes .f32 acc)
  rw [←output_address_closed p thread pre.expertGrids pre.rowNoWrap pre.columnNoWrap] at valid
  exact ⟨hi,Except.ok.inj (actual.symm.trans valid)⟩

theorem consistent_writes_only_output (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (id : Nat) (byte : PhysicalByte) (value : SymbolicByte)
    (written : (e.toGraph rf co sc).toByteGraph.writes id byte value) :
    byte.allocation=7 ∨ byte.allocation=8:=by
  obtain ⟨thread,acc,clock,access,hr,hc,event,actual,physical⟩:=
    complete_write_global_access p profile initial routes inputs weights pre e consistent complete rf co sc id byte value written
  obtain ⟨hi,same⟩:=valid_output_access p initial routes inputs weights pre thread acc access hr hc actual
  rw [same] at physical
  obtain ⟨j,equal,_⟩:=buffer_access_physical p initial routes inputs weights pre
    (outputBuffer p thread pre.expertGrids) ⟨row p thread*p.arena.h.toNat+col p thread,hi⟩
    (realBytes .f32 acc) byte value physical
  have bound:=(expert_word_nat p thread pre.expertGrids).2
  rw [equal]
  have possibilities : thread.block.z.val=0 ∨ thread.block.z.val=1:=by omega
  rcases possibilities with hz|hz <;> simp [allocation,outputBuffer,hz]

theorem consistent_input_unwritten (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (alloc offset id : Nat) (notE0 : alloc≠7) (notE1 : alloc≠8) (value : SymbolicByte) :
    ¬(e.toGraph rf co sc).toByteGraph.writes id ⟨alloc,offset⟩ value:=by
  intro written
  rcases consistent_writes_only_output p profile initial routes inputs weights pre e consistent complete
    rf co sc id ⟨alloc,offset⟩ value written with h|h
  · exact notE0 h
  · exact notE1 h

theorem consistent_input_untainted (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (rf : PhysicalByte → WriteSource → Nat → Prop)
    (co : PhysicalByte → WriteSource → WriteSource → Prop) (sc : Rel Nat)
    (cause : PhysicalByte → Rel Nat) (alloc offset id : Nat) (notE0 : alloc≠7) (notE1 : alloc≠8) :
    ¬(e.toGraph rf co sc).toByteGraph.tainted (e.toGraph rf co sc).po cause id ⟨alloc,offset⟩:=by
  rintro (⟨w,v,hw,_,_⟩|⟨w,z,v,u,hw,_,_,_⟩)
  · exact consistent_input_unwritten p profile initial routes inputs weights pre e consistent complete
      rf co sc alloc offset w notE0 notE1 v hw
  · exact consistent_input_unwritten p profile initial routes inputs weights pre e consistent complete
      rf co sc alloc offset w notE0 notE1 v hw

#print axioms valid_output_access
#print axioms consistent_writes_only_output
#print axioms consistent_input_unwritten
#print axioms consistent_input_untainted
end MoEExperts
