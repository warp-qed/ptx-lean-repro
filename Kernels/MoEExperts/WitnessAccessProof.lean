import Kernels.MoEExperts.WitnessHistoryProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem row_inactive_nat (p : Params) (thread : ThreadCoord (geometry p)) (bound : p.grid.y*p.block.y≤2^32) :
    rowInactive p thread p.arena.n=decide (p.arena.n.toNat≤row p thread):=by
  have word : (rowWord p thread).toNat=row p thread:=row_word_no_wrap p thread bound
  change decide (p.arena.n.toNat≤(rowWord p thread).toNat)=_
  rw [word]
theorem col_inactive_nat (p : Params) (thread : ThreadCoord (geometry p)) (bound : p.grid.x*p.block.x≤2^32) :
    colInactive p thread p.arena.h=decide (p.arena.h.toNat≤col p thread):=by
  have word : (colWord p thread).toNat=col p thread:=col_word_no_wrap p thread bound
  change decide (p.arena.h.toNat≤(colWord p thread).toNat)=_
  rw [word]

theorem witness_route_valid (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (p.arena.pointer 2+routeOffset p thread) (encodeInteger .w32 (BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val)) 4=
      .ok (witnessRoute p initial routes inputs weights pre thread hr):=by
  rw [route_address_closed p thread pre.rowNoWrap]
  exact buffer_access_valid p initial routes inputs weights pre thread 0 ⟨row p thread,hr⟩ _

theorem witness_write_valid (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) (acc : ℝ) :
    MachineState.makeMemoryAccess (memory p) ((geometry p).threadId thread) .global
      (outputAddress (rowWord p thread) (colWord p thread) p.arena.h (selectedOutput p thread))
      ⟨4,by decide,realBytes .f32 acc⟩ 4=.ok (witnessWrite p initial routes inputs weights pre thread hr hc acc):=by
  rw [output_address_closed p thread pre.expertGrids pre.rowNoWrap pre.columnNoWrap]
  exact buffer_access_valid p initial routes inputs weights pre thread (outputBuffer p thread pre.expertGrids)
    (outputCell p thread pre.expertGrids hr hc) (realBytes .f32 acc)

theorem witness_entry_query (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    (selectedEntry p thread (parameterPrefix p thread (parameterArguments p) 9)
      (BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val)
      (witnessRoute p initial routes inputs weights pre thread hr)).query=1:=by
  have activeRow : rowInactive p thread p.arena.n=false:=by
    rw [row_inactive_nat p thread pre.rowNoWrap];exact decide_eq_false (by omega)
  have activeCol : colInactive p thread p.arena.h=false:=by
    rw [col_inactive_nat p thread pre.columnNoWrap];exact decide_eq_false (by omega)
  have frame:=selected_entry_frame p thread (parameterPrefix p thread (parameterArguments p) 9)
    (BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val) (witnessRoute p initial routes inputs weights pre thread hr)
    activeRow activeCol
  rw [frame.2.1,(parameter_prefix_frame p thread (parameterArguments p) 9 (by omega)).2.2.1]

#print axioms row_inactive_nat
#print axioms col_inactive_nat
#print axioms witness_route_valid
#print axioms witness_write_valid
#print axioms witness_entry_query
end MoEExperts
