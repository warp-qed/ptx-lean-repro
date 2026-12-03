import Kernels.MoEExperts.HistoryProductProof
import Kernels.MoEExperts.RouteChoiceProof
namespace MoEExperts
open PTX.Model
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem selected_output_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final p thread)
    (value : BitVec 32) (route : MemoryAccess SymbolicByte) (history : List IterationData)
    (write : MemoryAccess SymbolicByte) (kind : d.outcome=.selected value route history write) :
    ∃ (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat),
      historyAccumulator history=MoEPipeline.expertValue p.arena.d.toNat p.arena.h.toNat
        (routes ⟨row p thread,hr⟩) (expertIndex p thread pre.expertGrids) (inputs ⟨row p thread,hr⟩)
        weights ⟨col p thread,hc⟩:=by
  obtain ⟨hr,actual⟩:=consistent_route_value p profile initial routes inputs weights pre e consistent complete thread
    d valid final value route (Or.inr ⟨history,write,kind⟩)
  obtain ⟨hr',hc,product⟩:=consistent_selected_product p profile initial routes inputs weights pre e consistent complete
    thread d valid final value route history write kind
  have facts:=valid.2
  rw [kind] at facts
  have selected:=facts.2.2.1
  rw [actual,route_different_choice p thread pre.expertGrids] at selected
  have same : routes ⟨row p thread,hr⟩=expertIndex p thread pre.expertGrids:=
    not_ne_iff.mp (of_decide_eq_false selected)
  refine ⟨hr,hc,?_⟩
  simpa only [MoEPipeline.expertValue,ite_eq_left same.symm] using product

def ThreadData.outputValue (d : ThreadData) : ℝ :=
  match d.outcome with | .selected _ _ history _=>historyAccumulator history | _=>0
def ThreadData.hasOutput (d : ThreadData) : Prop :=
  match d.outcome with | .rowInactive | .colInactive=>False | _=>True

theorem data_output_value (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (routes : Fin p.arena.n.toNat → Fin 2)
    (inputs : Fin p.arena.n.toNat → Fin p.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin p.arena.d.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial routes inputs weights)
    (e : ObservedExecution (kernel p profile initial)) (consistent : Consistent e) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (d : ThreadData)
    (valid : d.valid p thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final p thread)
    (active : d.hasOutput) :
    ∃ (hr : row p thread<p.arena.n.toNat) (hc : col p thread<p.arena.h.toNat),
      d.outputValue=MoEPipeline.expertValue p.arena.d.toNat p.arena.h.toNat
        (routes ⟨row p thread,hr⟩) (expertIndex p thread pre.expertGrids) (inputs ⟨row p thread,hr⟩)
        weights ⟨col p thread,hc⟩:=by
  cases kind : d.outcome with
  | rowInactive=>simp [ThreadData.hasOutput,kind] at active
  | colInactive=>simp [ThreadData.hasOutput,kind] at active
  | unselected value route write=>
    simpa only [ThreadData.outputValue,kind] using
      unselected_output_value p profile initial routes inputs weights pre e consistent complete thread d valid final value route write kind
  | selected value route history write=>
    simpa only [ThreadData.outputValue,kind] using
      selected_output_value p profile initial routes inputs weights pre e consistent complete thread d valid final value route history write kind

#print axioms selected_output_value
#print axioms data_output_value
end MoEExperts
