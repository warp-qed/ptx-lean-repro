import Kernels.MoEPipeline.HistoryExpertOutputValueProof
import Kernels.MoEExperts.ProducedThreadProof

namespace MoEPipeline
open PTX.Model MoEExperts
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem experts_coverage_facts (cfg : Config) (valid : cfg.Valid) :
    MoEExperts.HistoryTrace.CoverageFacts (expertParams cfg) :=
  ⟨valid.expertGeometry,valid.expertRows,valid.expertColumns,valid.expertGrids,valid.expertBlock⟩

/-- A completed covered Experts thread contributes its real mathematical
output store to the SAME history graph. Expected values are a conclusion,
not the semantics of a new store or Observer. -/
theorem actual_history_experts_producer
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
    (thread : ThreadCoord (geometry (expertParams cfg)))
    (hr : row (expertParams cfg) thread<cfg.arena.n.toNat)
    (hc : col (expertParams cfg) thread<cfg.arena.h.toNat) :
    ∃ write,∀ j : Fin 4,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write
      (outputByte (expertParams cfg) thread cfgValid.expertGrids j)
      (realBytes .f32 (expertValue cfg.arena.d.toNat cfg.arena.h.toNat
        (choices cfg scores0 scores1 ⟨row (expertParams cfg) thread,hr⟩)
        (expertIndex (expertParams cfg) thread cfgValid.expertGrids)
        (inputs ⟨row (expertParams cfg) thread,hr⟩) weights ⟨col (expertParams cfg) thread,hc⟩) j) := by
  have member : (⟨kernel (expertParams cfg) profile localInitial,e⟩ : SequentialSnapshot)∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨1,snapshotFound⟩
  have localComplete:=trace.snapshot_complete _ member complete
  obtain ⟨d,dataValid,active,dataFinal⟩:=HistoryTrace.address_completed_active_data (expertParams cfg)
    (experts_address_facts cfg cfgValid) profile localInitial e localComplete thread hr hc
  obtain ⟨_,_,value⟩:=actual_history_experts_data_output_value
    cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial localInitial routingExecution e routingFound snapshotFound thread d dataValid dataFinal active
  obtain ⟨localIndex,access,event,writes⟩:=HistoryTrace.address_output_event_for_data (expertParams cfg)
    (experts_address_facts cfg cfgValid) profile localInitial e w.rf w.co w.sc thread d dataValid dataFinal active
  have bounded:=(List.getElem?_eq_some_iff.mp event).1
  let localId : Fin e.events.length:=⟨localIndex,bounded⟩
  refine ⟨trace.offset 1+localIndex,?_⟩
  intro j
  apply (historyMemoryPlan.graph_source_at_stage trace w.rf w.co w.sc 1 _ snapshotFound localId _ _).mpr
  refine ⟨outputByte (expertParams cfg) thread cfgValid.expertGrids j,?_,?_⟩
  · have mapped:=history_buffer_resolves trace 1
      (MoEExperts.bufferIndex (outputBuffer (expertParams cfg) thread cfgValid.expertGrids))
      (4*(row (expertParams cfg) thread*cfg.arena.h.toNat+col (expertParams cfg) thread)+j.val)
    rw [MoEExperts.buffer_allocation (outputBuffer (expertParams cfg) thread cfgValid.expertGrids),
      MoEExperts.output_buffer_allocation (expertParams cfg) thread cfgValid.expertGrids] at mapped
    exact mapped
  · rw [value] at writes
    exact writes j

/-- Static coverage supplies a real producer for each expert matrix cell,
without constructing a fictitious local Pre or local Consistent proof. -/
theorem actual_history_expert_cell_producer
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
    (expert : Fin 2) (r : Fin cfg.arena.n.toNat) (c : Fin cfg.arena.h.toNat) :
    ∃ write,∀ j : Fin 4,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write
      ⟨7+expert.val,4*(r.val*cfg.arena.h.toNat+c.val)+j.val⟩
      (realBytes .f32 (expertMatrix cfg scores0 scores1 inputs weights expert r c) j) := by
  let facts:=experts_coverage_facts cfg cfgValid
  let thread:=HistoryTrace.outputThread (expertParams cfg) facts expert r c
  have rowSame : row (expertParams cfg) thread=r.val:=HistoryTrace.output_thread_row (expertParams cfg) facts expert r c
  have colSame : col (expertParams cfg) thread=c.val:=HistoryTrace.output_thread_col (expertParams cfg) facts expert r c
  have expertSame : expertIndex (expertParams cfg) thread cfgValid.expertGrids=expert:=
    HistoryTrace.output_thread_expert (expertParams cfg) facts expert r c
  have hr : row (expertParams cfg) thread<cfg.arena.n.toNat := by rw [rowSame];exact r.isLt
  have hc : col (expertParams cfg) thread<cfg.arena.h.toNat := by rw [colSame];exact c.isLt
  obtain ⟨write,writes⟩:=actual_history_experts_producer
    cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial localInitial routingExecution e routingFound snapshotFound thread hr hc
  have rowFin : (⟨row (expertParams cfg) thread,hr⟩ : Fin cfg.arena.n.toNat)=r:=Fin.ext rowSame
  have colFin : (⟨col (expertParams cfg) thread,hc⟩ : Fin cfg.arena.h.toNat)=c:=Fin.ext colSame
  refine ⟨write,?_⟩
  intro j
  have actual:=writes j
  rw [rowFin,colFin] at actual
  simp only [outputByte] at actual
  rw [expertSame,rowSame,colSame] at actual
  exact actual

#print axioms experts_coverage_facts
#print axioms actual_history_experts_producer
#print axioms actual_history_expert_cell_producer
end MoEPipeline
