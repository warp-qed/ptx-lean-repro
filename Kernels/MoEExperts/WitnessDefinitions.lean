import Kernels.MoEExperts.ConstructiveRunProof
import Kernels.MoEExperts.PreSatisfiabilityProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

def witnessAnswers (p : Params) : ∀ slot,ParameterAnswer slot:=expectedAnswer p
def witnessOracle (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (grids : p.grid.z=2) (thread : ThreadCoord (geometry p)) : Oracle:=fun query=>
  if parameter : query<9 then .scalar (witnessAnswers p ⟨query,parameter⟩).value
  else if hr : row p thread<p.arena.n.toNat then
    if query=9 then .scalar (.bits 32 (BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val))
    else if hc : col p thread<p.arena.h.toNat then
      if hk : (query-10)/2<p.arena.d.toNat then
        if (query-10)%2=0 then .scalar (.real .f32 (inputs ⟨row p thread,hr⟩ ⟨(query-10)/2,hk⟩))
        else .scalar (.real .f32 (weights (expertIndex p thread grids) ⟨(query-10)/2,hk⟩ ⟨col p thread,hc⟩))
      else .scalar (.bits 32 0)
    else .scalar (.bits 32 0)
  else .scalar (.bits 32 0)

noncomputable def witnessRoute (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) : MemoryAccess SymbolicByte :=
  bufferAccess p 0 ⟨row p thread,hr⟩ (integerBytes 4 (BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val))
    (buffer_no_wrap p initial routes inputs weights pre 0)
noncomputable def witnessWrite (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) (acc : ℝ) :
    MemoryAccess SymbolicByte :=
  bufferAccess p (outputBuffer p thread pre.expertGrids) (outputCell p thread pre.expertGrids hr hc)
    (realBytes .f32 acc) (buffer_no_wrap p initial routes inputs weights pre (outputBuffer p thread pre.expertGrids))
noncomputable def witnessIteration (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) (k : Fin p.arena.d.toNat) : IterationData:=
  ⟨inputs ⟨row p thread,hr⟩ k,weights (expertIndex p thread pre.expertGrids) k ⟨col p thread,hc⟩,
    bufferAccess p 1 ⟨row p thread*p.arena.d.toNat+k.val,matrix_cell_lt hr k.isLt⟩
      (realBytes .f32 (inputs ⟨row p thread,hr⟩ k)) (buffer_no_wrap p initial routes inputs weights pre 1),
    bufferAccess p (weightBuffer p thread pre.expertGrids)
      ⟨k.val*p.arena.h.toNat+col p thread,by rw [weight_buffer_elements];exact matrix_cell_lt k.isLt hc⟩
      (realBytes .f32 (weights (expertIndex p thread pre.expertGrids) k ⟨col p thread,hc⟩))
      (buffer_no_wrap p initial routes inputs weights pre (weightBuffer p thread pre.expertGrids))⟩
noncomputable def witnessHistory (p : Params) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) :
    (count : Nat) → count≤p.arena.d.toNat → List IterationData
  | 0,_=>[]
  | count+1,bound=>
      witnessIteration p initial routes inputs weights pre thread hr hc ⟨count,by omega⟩::
        witnessHistory p initial routes inputs weights pre thread hr hc count (by omega)

theorem witness_oracle_parameters (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (grids : p.grid.z=2) (thread : ThreadCoord (geometry p)) (slot : ParameterSlot) :
    witnessOracle p routes inputs weights grids thread slot.val=.scalar (witnessAnswers p slot).value:=by
  simp [witnessOracle,slot.isLt]

theorem witness_oracle_route (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (grids : p.grid.z=2) (thread : ThreadCoord (geometry p)) (hr : row p thread<p.arena.n.toNat) :
    witnessOracle p routes inputs weights grids thread 9=
      .scalar (.bits 32 (BitVec.ofNat 32 (routes ⟨row p thread,hr⟩).val)):=by
  simp [witnessOracle,hr]

theorem witness_oracle_x (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (grids : p.grid.z=2) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) (k : Fin p.arena.d.toNat) :
    witnessOracle p routes inputs weights grids thread (10+2*k.val)=.scalar (.real .f32 (inputs ⟨row p thread,hr⟩ k)):=by
  have before : ¬10+2*k.val<9:=by omega
  have neq : 10+2*k.val≠9:=by omega
  have divide : (10+2*k.val-10)/2=k.val:=by omega
  have modulo : (10+2*k.val-10)%2=0:=by omega
  simp [witnessOracle,before,neq,hr,hc,divide,modulo,k.isLt]
theorem witness_oracle_weight (p : Params)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (grids : p.grid.z=2) (thread : ThreadCoord (geometry p))
    (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat) (k : Fin p.arena.d.toNat) :
    witnessOracle p routes inputs weights grids thread (11+2*k.val)=
      .scalar (.real .f32 (weights (expertIndex p thread grids) k ⟨col p thread,hc⟩)):=by
  have before : ¬11+2*k.val<9:=by omega
  have neq : 11+2*k.val≠9:=by omega
  have divide : (11+2*k.val-10)/2=k.val:=by omega
  have modulo : (11+2*k.val-10)%2=1:=by omega
  simp [witnessOracle,before,neq,hr,hc,divide,modulo,k.isLt]

#print axioms witness_oracle_parameters
#print axioms witness_oracle_route
#print axioms witness_oracle_x
#print axioms witness_oracle_weight
end MoEExperts
