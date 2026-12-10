import Kernels.MoEPipeline.HistoryCombineValueProof
import Kernels.MoECombine.ProducedThreadProof

namespace MoEPipeline
open PTX.Model MoECombine
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

theorem combine_coverage_facts (cfg : Config) (valid : cfg.Valid) :
    MoECombine.HistoryTrace.CoverageFacts (combineParams cfg) :=
  ⟨valid.combineGeometry,valid.combineRows,valid.combineColumns,valid.combineGrids,valid.combineBlock⟩

theorem actual_history_combine_producer
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initialSpec : InitialSpec cfg scores0 scores1 inputs weights initial)
    (routingInitial expertsInitial localInitial : InitialMemory)
    (routingExecution : ObservedExecution (MoERouting.kernel (routingParams cfg) profile routingInitial))
    (expertsExecution : ObservedExecution (MoEExperts.kernel (expertParams cfg) profile expertsInitial))
    (e : ObservedExecution (MoECombine.kernel (combineParams cfg) profile localInitial))
    (routingFound : trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile routingInitial,routingExecution⟩)
    (expertsFound : trace.snapshots[1]?=some ⟨MoEExperts.kernel (expertParams cfg) profile expertsInitial,expertsExecution⟩)
    (snapshotFound : trace.snapshots[2]?=some ⟨MoECombine.kernel (combineParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (MoECombine.geometry (combineParams cfg)))
    (hr : MoECombine.row (combineParams cfg) thread<cfg.arena.n.toNat)
    (hc : MoECombine.col (combineParams cfg) thread<cfg.arena.h.toNat) :
    ∃ write,∀ j : Fin 4,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write
      ⟨9,4*(MoECombine.row (combineParams cfg) thread*cfg.arena.h.toNat+MoECombine.col (combineParams cfg) thread)+j.val⟩
      (realBytes .f32 (expertMatrix cfg scores0 scores1 inputs weights 0
          ⟨row (combineParams cfg) thread,hr⟩ ⟨col (combineParams cfg) thread,hc⟩+
        expertMatrix cfg scores0 scores1 inputs weights 1
          ⟨row (combineParams cfg) thread,hr⟩ ⟨col (combineParams cfg) thread,hc⟩) j) := by
  have member : (⟨MoECombine.kernel (combineParams cfg) profile localInitial,e⟩ : SequentialSnapshot)∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨2,snapshotFound⟩
  have localComplete:=trace.snapshot_complete _ member complete
  obtain ⟨d,left,right,readA,readB,write,valid,answers,dataFinal,kind⟩:=
    HistoryTrace.address_completed_active_data (combineParams cfg) (combine_address_facts cfg cfgValid)
      profile localInitial e localComplete thread hr hc
  obtain ⟨_,_,leftValue,rightValue⟩:=actual_history_combine_input_values
    cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial expertsInitial localInitial routingExecution expertsExecution e routingFound expertsFound snapshotFound thread d valid dataFinal left right readA readB write kind
  obtain ⟨localIndex,event,writes⟩:=HistoryTrace.address_output_event_for_data (combineParams cfg)
    (combine_address_facts cfg cfgValid) profile localInitial e w.rf w.co w.sc
    thread d valid dataFinal left right readA readB write kind
  have bounded:=(List.getElem?_eq_some_iff.mp event).1
  let localId : Fin e.events.length:=⟨localIndex,bounded⟩
  refine ⟨trace.offset 2+localIndex,?_⟩
  intro j
  apply (historyMemoryPlan.graph_source_at_stage trace w.rf w.co w.sc 2 _ snapshotFound localId _ _).mpr
  refine ⟨⟨9,4*(row (combineParams cfg) thread*cfg.arena.h.toNat+col (combineParams cfg) thread)+j.val⟩,?_,?_⟩
  · exact history_buffer_resolves trace 2 output _
  · rw [leftValue,rightValue] at writes
    exact writes j

/-- For every output cell,the common graph contains the actual Combine
store of the original selected-expert matrix result. -/
theorem actual_history_output_cell_producer
    (cfg : Config) (profile : MachineProfile) (cfgValid : cfg.Valid)
    (trace : SequentialTrace (stages cfg profile) initial final) (complete : trace.Complete)
    (w : ConsistencyWitness) (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initialSpec : InitialSpec cfg scores0 scores1 inputs weights initial)
    (routingInitial expertsInitial localInitial : InitialMemory)
    (routingExecution : ObservedExecution (MoERouting.kernel (routingParams cfg) profile routingInitial))
    (expertsExecution : ObservedExecution (MoEExperts.kernel (expertParams cfg) profile expertsInitial))
    (e : ObservedExecution (MoECombine.kernel (combineParams cfg) profile localInitial))
    (routingFound : trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile routingInitial,routingExecution⟩)
    (expertsFound : trace.snapshots[1]?=some ⟨MoEExperts.kernel (expertParams cfg) profile expertsInitial,expertsExecution⟩)
    (snapshotFound : trace.snapshots[2]?=some ⟨MoECombine.kernel (combineParams cfg) profile localInitial,e⟩)
    (r : Fin cfg.arena.n.toNat) (c : Fin cfg.arena.h.toNat) :
    ∃ write,∀ j : Fin 4,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write
      ⟨9,4*(r.val*cfg.arena.h.toNat+c.val)+j.val⟩
      (realBytes .f32 (finalMatrix cfg scores0 scores1 inputs weights r c) j) := by
  let facts:=combine_coverage_facts cfg cfgValid
  let thread:=HistoryTrace.outputThread (combineParams cfg) facts r c
  have rowSame : row (combineParams cfg) thread=r.val:=HistoryTrace.output_thread_row (combineParams cfg) facts r c
  have colSame : col (combineParams cfg) thread=c.val:=HistoryTrace.output_thread_col (combineParams cfg) facts r c
  have hr : row (combineParams cfg) thread<cfg.arena.n.toNat := by rw [rowSame];exact r.isLt
  have hc : col (combineParams cfg) thread<cfg.arena.h.toNat := by rw [colSame];exact c.isLt
  obtain ⟨write,writes⟩:=actual_history_combine_producer
    cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial expertsInitial localInitial routingExecution expertsExecution e routingFound expertsFound snapshotFound thread hr hc
  have rowFin : (⟨row (combineParams cfg) thread,hr⟩ : Fin cfg.arena.n.toNat)=r:=Fin.ext rowSame
  have colFin : (⟨col (combineParams cfg) thread,hc⟩ : Fin cfg.arena.h.toNat)=c:=Fin.ext colSame
  have sum : expertMatrix cfg scores0 scores1 inputs weights 0 r c+
      expertMatrix cfg scores0 scores1 inputs weights 1 r c=finalMatrix cfg scores0 scores1 inputs weights r c :=
    combine_selected_linear cfg.arena.d.toNat cfg.arena.h.toNat (choices cfg scores0 scores1 r) (inputs r) weights c
  refine ⟨write,?_⟩
  intro j
  have actual:=writes j
  rw [rowFin,colFin] at actual
  rw [rowSame,colSame,sum] at actual
  exact actual

#print axioms combine_coverage_facts
#print axioms actual_history_combine_producer
#print axioms actual_history_output_cell_producer
end MoEPipeline
