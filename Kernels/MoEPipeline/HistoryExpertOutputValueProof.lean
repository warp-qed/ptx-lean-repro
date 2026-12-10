import Kernels.MoEPipeline.HistoryExpertProductProof
import Kernels.MoEPipeline.HistoryExpertRouteValueProof
import Kernels.MoEExperts.OutputDataProof

namespace MoEPipeline
open PTX.Model MoEExperts
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- The actual route and loop values are derived from the same stream
witness and the original initialization;local Consistent is not assumed. -/
theorem actual_history_experts_unselected_output_value
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initialSpec : InitialSpec cfg scores0 scores1 inputs weights initial)
    (routingInitial localInitial : InitialMemory)
    (routingExecution : ObservedExecution (MoERouting.kernel (routingParams cfg) profile routingInitial))
    (e : ObservedExecution (kernel (expertParams cfg) profile localInitial))
    (routingFound : trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile routingInitial,routingExecution⟩)
    (snapshotFound : trace.snapshots[1]?=some ⟨kernel (expertParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (geometry (expertParams cfg))) (d : ThreadData)
    (valid : d.valid (expertParams cfg) thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final (expertParams cfg) thread)
    (value : BitVec 32) (route write : MemoryAccess SymbolicByte) (kind : d.outcome=.unselected value route write) :
    ∃ (hr : row (expertParams cfg) thread<(expertParams cfg).arena.n.toNat) (hc : col (expertParams cfg) thread<(expertParams cfg).arena.h.toNat),
      0=MoEPipeline.expertValue (expertParams cfg).arena.d.toNat (expertParams cfg).arena.h.toNat
        ((choices cfg scores0 scores1) ⟨row (expertParams cfg) thread,hr⟩) (expertIndex (expertParams cfg) thread cfgValid.expertGrids) (inputs ⟨row (expertParams cfg) thread,hr⟩)
        weights ⟨col (expertParams cfg) thread,hc⟩:=by
  obtain ⟨hr,actual⟩:=actual_history_experts_route_value cfg profile cfgValid trace complete w checks scores0 scores1 initialSpec.score0 initialSpec.score1 routingInitial localInitial routingExecution e routingFound snapshotFound thread
    d valid final value route (Or.inl ⟨write,kind⟩)
  have facts:=valid.2
  rw [kind] at facts
  have hc:=active_col_lt (expertParams cfg) thread cfgValid.expertColumnNoWrap facts.2.1
  have different:=facts.2.2.1
  rw [actual,route_different_choice (expertParams cfg) thread cfgValid.expertGrids] at different
  have mismatch : (choices cfg scores0 scores1) ⟨row (expertParams cfg) thread,hr⟩≠expertIndex (expertParams cfg) thread cfgValid.expertGrids:=of_decide_eq_true different
  exact ⟨hr,hc,by simp [MoEPipeline.expertValue,Ne.symm mismatch]⟩

#print axioms actual_history_experts_unselected_output_value

/-- The actual route and loop values are derived from the same stream
witness and the original initialization;local Consistent is not assumed. -/
theorem actual_history_experts_selected_output_value
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initialSpec : InitialSpec cfg scores0 scores1 inputs weights initial)
    (routingInitial localInitial : InitialMemory)
    (routingExecution : ObservedExecution (MoERouting.kernel (routingParams cfg) profile routingInitial))
    (e : ObservedExecution (kernel (expertParams cfg) profile localInitial))
    (routingFound : trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile routingInitial,routingExecution⟩)
    (snapshotFound : trace.snapshots[1]?=some ⟨kernel (expertParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (geometry (expertParams cfg))) (d : ThreadData)
    (valid : d.valid (expertParams cfg) thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final (expertParams cfg) thread)
    (value : BitVec 32) (route : MemoryAccess SymbolicByte) (history : List IterationData)
    (write : MemoryAccess SymbolicByte) (kind : d.outcome=.selected value route history write) :
    ∃ (hr : row (expertParams cfg) thread<(expertParams cfg).arena.n.toNat) (hc : col (expertParams cfg) thread<(expertParams cfg).arena.h.toNat),
      historyAccumulator history=MoEPipeline.expertValue (expertParams cfg).arena.d.toNat (expertParams cfg).arena.h.toNat
        ((choices cfg scores0 scores1) ⟨row (expertParams cfg) thread,hr⟩) (expertIndex (expertParams cfg) thread cfgValid.expertGrids) (inputs ⟨row (expertParams cfg) thread,hr⟩)
        weights ⟨col (expertParams cfg) thread,hc⟩:=by
  obtain ⟨hr,actual⟩:=actual_history_experts_route_value cfg profile cfgValid trace complete w checks scores0 scores1 initialSpec.score0 initialSpec.score1 routingInitial localInitial routingExecution e routingFound snapshotFound thread
    d valid final value route (Or.inr ⟨history,write,kind⟩)
  obtain ⟨hr',hc,product⟩:=actual_history_experts_selected_product cfg profile cfgValid trace complete w checks inputs initialSpec.inputs weights initialSpec.weights localInitial e snapshotFound
    thread d valid final value route history write kind
  have facts:=valid.2
  rw [kind] at facts
  have selected:=facts.2.2.1
  rw [actual,route_different_choice (expertParams cfg) thread cfgValid.expertGrids] at selected
  have same : (choices cfg scores0 scores1) ⟨row (expertParams cfg) thread,hr⟩=expertIndex (expertParams cfg) thread cfgValid.expertGrids:=
    not_ne_iff.mp (of_decide_eq_false selected)
  refine ⟨hr,hc,?_⟩
  simpa only [MoEPipeline.expertValue,ite_eq_left same.symm] using product

#print axioms actual_history_experts_selected_output_value

/-- The actual route and loop values are derived from the same stream
witness and the original initialization;local Consistent is not assumed. -/
theorem actual_history_experts_data_output_value
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initialSpec : InitialSpec cfg scores0 scores1 inputs weights initial)
    (routingInitial localInitial : InitialMemory)
    (routingExecution : ObservedExecution (MoERouting.kernel (routingParams cfg) profile routingInitial))
    (e : ObservedExecution (kernel (expertParams cfg) profile localInitial))
    (routingFound : trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile routingInitial,routingExecution⟩)
    (snapshotFound : trace.snapshots[1]?=some ⟨kernel (expertParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (geometry (expertParams cfg))) (d : ThreadData)
    (valid : d.valid (expertParams cfg) thread (e.execution.oracle thread)) (final : e.execution.finalState thread=d.final (expertParams cfg) thread)
    (active : d.hasOutput) :
    ∃ (hr : row (expertParams cfg) thread<(expertParams cfg).arena.n.toNat) (hc : col (expertParams cfg) thread<(expertParams cfg).arena.h.toNat),
      d.outputValue=MoEPipeline.expertValue (expertParams cfg).arena.d.toNat (expertParams cfg).arena.h.toNat
        ((choices cfg scores0 scores1) ⟨row (expertParams cfg) thread,hr⟩) (expertIndex (expertParams cfg) thread cfgValid.expertGrids) (inputs ⟨row (expertParams cfg) thread,hr⟩)
        weights ⟨col (expertParams cfg) thread,hc⟩:=by
  cases kind : d.outcome with
  | rowInactive=>simp [ThreadData.hasOutput,kind] at active
  | colInactive=>simp [ThreadData.hasOutput,kind] at active
  | unselected value route write=>
    simpa only [ThreadData.outputValue,kind] using
      actual_history_experts_unselected_output_value cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial localInitial routingExecution e routingFound snapshotFound thread d valid final value route write kind
  | selected value route history write=>
    simpa only [ThreadData.outputValue,kind] using
      actual_history_experts_selected_output_value cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial localInitial routingExecution e routingFound snapshotFound thread d valid final value route history write kind

#print axioms actual_history_experts_data_output_value

end MoEPipeline
