import Kernels.MoEExperts.WitnessDefinitions
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem witness_history_length (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (count : Nat) (bound : count≤p.arena.d.toNat) :
    (witnessHistory p initial routes inputs weights pre thread hr hc count bound).length=count:=by
  induction count with
  | zero=>rfl
  | succ count ih=>simp only [witnessHistory,List.length_cons,ih]

theorem witness_history_product (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (count : Nat) (bound : count≤p.arena.d.toNat) :
    historyAccumulator (witnessHistory p initial routes inputs weights pre thread hr hc count bound)=
      partialDot p.arena.d.toNat p.arena.h.toNat (inputs ⟨row p thread,hr⟩)
        (weights (expertIndex p thread pre.expertGrids)) ⟨col p thread,hc⟩ count:=by
  induction count with
  | zero=>simp [witnessHistory,historyAccumulator,partial_dot_zero]
  | succ count ih=>
    simp only [witnessHistory,historyAccumulator]
    rw [ih (by omega)]
    exact (partial_dot_step p.arena.d.toNat p.arena.h.toNat (inputs ⟨row p thread,hr⟩)
      (weights (expertIndex p thread pre.expertGrids)) ⟨col p thread,hc⟩ count (by omega)).symm

theorem witness_history_valid (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat)
    (entry : MachineState) (entryQuery : entry.query=10)
    (count : Nat) (bound : count≤p.arena.d.toNat) :
    HistoryValid p thread (witnessOracle p routes inputs weights pre.expertGrids thread) entry p.arena.d
      (p.arena.pointer 3+xRowBytes p thread) (selectedWeight p thread+columnBytes p thread) (strideBytes p)
      (witnessHistory p initial routes inputs weights pre thread hr hc count bound):=by
  induction count with
  | zero=>trivial
  | succ count ih=>
    have previous:=ih (by omega)
    have length:=witness_history_length p initial routes inputs weights pre thread hr hc count (by omega)
    have metadata:=history_metadata p thread (witnessOracle p routes inputs weights pre.expertGrids thread)
      entry p.arena.d (p.arena.pointer 3+xRowBytes p thread)
      (selectedWeight p thread+columnBytes p thread) (strideBytes p)
      (witnessHistory p initial routes inputs weights pre thread hr hc count (by omega)) previous
    have query : (historyState p thread entry p.arena.d (p.arena.pointer 3+xRowBytes p thread)
        (selectedWeight p thread+columnBytes p thread) (strideBytes p)
        (witnessHistory p initial routes inputs weights pre thread hr hc count (by omega))).query=10+2*count:=by
      rw [metadata.1,entryQuery,length]
    simp only [witnessHistory,HistoryValid]
    refine ⟨previous,by rw [length];omega,?_,?_,?_,?_⟩
    · rw [query]
      exact witness_oracle_x p routes inputs weights pre.expertGrids thread hr hc ⟨count,by omega⟩
    · rw [query]
      have index : 10+2*count+1=11+2*count:=by omega
      rw [index]
      exact witness_oracle_weight p routes inputs weights pre.expertGrids thread hr hc ⟨count,by omega⟩
    · rw [length,input_x_pointer_closed p thread pre.rowNoWrap]
      exact buffer_access_valid p initial routes inputs weights pre thread 1
        ⟨row p thread*p.arena.d.toNat+count,matrix_cell_lt hr (by omega)⟩
        (realBytes .f32 (inputs ⟨row p thread,hr⟩ ⟨count,by omega⟩))
    · rw [length,input_weight_pointer_closed p thread pre.expertGrids pre.columnNoWrap]
      exact buffer_access_valid p initial routes inputs weights pre thread (weightBuffer p thread pre.expertGrids)
        ⟨count*p.arena.h.toNat+col p thread,by rw [weight_buffer_elements];exact matrix_cell_lt (by omega) hc⟩
        (realBytes .f32 (weights (expertIndex p thread pre.expertGrids) ⟨count,by omega⟩ ⟨col p thread,hc⟩))

#print axioms witness_history_length
#print axioms witness_history_product
#print axioms witness_history_valid
end MoEExperts
