import Kernels.MoEExperts.RouteValueProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem route_different_choice (p : Params) (thread : ThreadCoord (geometry p)) (grids : p.grid.z=2)
    (choice : Fin 2) :
    routeDifferent p thread (BitVec.ofNat 32 choice.val)=decide (choice≠expertIndex p thread grids):=by
  have bound:=(expert_word_nat p thread grids).2
  have possibilities : thread.block.z.val=0 ∨ thread.block.z.val=1:=by omega
  fin_cases choice <;> rcases possibilities with hz|hz <;>
    simp [routeDifferent,integerCompare,expertWord,expertIndex,hz]

theorem unselected_output_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final p thread)
    (value : BitVec 32) (route write : MemoryAccess SymbolicByte) (kind : d.outcome=.unselected value route write) :
    ∃ (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat),
      0=MoEPipeline.expertValue p.arena.d.toNat p.arena.h.toNat
        (routes ⟨row p thread,hr⟩) (expertIndex p thread pre.expertGrids) (inputs ⟨row p thread,hr⟩)
        weights ⟨col p thread,hc⟩:=by
  obtain ⟨hr,actual⟩:=consistent_route_value p profile initial routes inputs weights pre e consistent complete thread
    d valid final value route (Or.inl ⟨write,kind⟩)
  have facts:=valid.2
  rw [kind] at facts
  have hc:=active_col_lt p thread pre.columnNoWrap facts.2.1
  have different:=facts.2.2.1
  rw [actual,route_different_choice p thread pre.expertGrids] at different
  have mismatch : routes ⟨row p thread,hr⟩≠expertIndex p thread pre.expertGrids:=of_decide_eq_true different
  exact ⟨hr,hc,by simp [MoEPipeline.expertValue,Ne.symm mismatch]⟩

#print axioms route_different_choice
#print axioms unselected_output_value
end MoEExperts
