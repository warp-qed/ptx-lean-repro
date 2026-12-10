import Kernels.MoEPipeline.HistoryExpertProducerProof
import Kernels.MoEPipeline.HistoryProducedInputProof

namespace MoEPipeline
open PTX.Model MoECombine
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- A real Combine input load reads the value stored by the actual Experts
launch in the same history;local input initialization is not postulated. -/
theorem actual_history_combine_scalar_value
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
    (buffer : MoECombine.Buffer) (isInput : buffer.val<2)
    (r : Fin cfg.arena.n.toNat) (c : Fin cfg.arena.h.toNat) (value : ℝ) (id clock : Nat)
    (hi : r.val*cfg.arena.h.toNat+c.val<MoECombine.elements (combineParams cfg))
    (event : e.events[id]?=some (inputEvent (combineParams cfg) thread clock
      (bufferAccess (combineParams cfg) buffer ⟨r.val*cfg.arena.h.toNat+c.val,hi⟩ (realBytes .f32 value)
        (HistoryTrace.address_buffer_no_wrap (combineParams cfg) (combine_address_facts cfg cfgValid) buffer)))) :
    value=expertMatrix cfg scores0 scores1 inputs weights ⟨buffer.val,isInput⟩ r c := by
  let expert : Fin 2:=⟨buffer.val,isInput⟩
  obtain ⟨write,writes⟩:=actual_history_expert_cell_producer cfg profile cfgValid trace complete w checks
    scores0 scores1 inputs weights initialSpec routingInitial expertsInitial routingExecution expertsExecution
    routingFound expertsFound expert r c
  have firstWrite:=writes 0
  obtain ⟨operation,record,_⟩:=firstWrite
  change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? write=some operation at record
  rw [historyMemoryPlan.graph_memory] at record
  have located : ∃ writer,trace.locate write=some writer := by
    cases found : trace.locate write with
    | none=>simp [found] at record
    | some writer=>exact ⟨writer,rfl⟩
  obtain ⟨writer,writeFound⟩:=located
  have bounded:=(List.getElem?_eq_some_iff.mp event).1
  let localId : Fin e.events.length:=⟨id,bounded⟩
  let reader : SequentialLocatedEvent:=⟨2,⟨MoECombine.kernel (combineParams cfg) profile localInitial,e⟩,localId⟩
  let read:=trace.offset 2+id
  have readFound : trace.locate read=some reader:=SequentialTrace.locate_at_stage trace 2 _ snapshotFound localId
  apply represented_real_unique .f32 (realBytes .f32 value) value
    (expertMatrix cfg scores0 scores1 inputs weights expert r c) (realBytes_represents _ _)
  intro j
  exact actual_history_combine_input_byte_value cfg profile cfgValid trace complete w checks read write reader writer
    readFound writeFound rfl localInitial e rfl thread buffer isInput ⟨r.val*cfg.arena.h.toNat+c.val,hi⟩
    (realBytes .f32 value) clock event j
    (realBytes .f32 (expertMatrix cfg scores0 scores1 inputs weights expert r c) j) (writes j)

theorem actual_history_combine_input_values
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
    (thread : ThreadCoord (MoECombine.geometry (combineParams cfg))) (d : MoECombine.ThreadData)
    (valid : d.valid (combineParams cfg) thread)
    (dataFinal : e.execution.finalState thread=d.final (combineParams cfg) thread)
    (left right : ℝ) (readA readB write : MemoryAccess SymbolicByte)
    (kind : d.outcome=.active left right readA readB write) :
    ∃ (hr : MoECombine.row (combineParams cfg) thread<cfg.arena.n.toNat)
      (hc : MoECombine.col (combineParams cfg) thread<cfg.arena.h.toNat),
      left=expertMatrix cfg scores0 scores1 inputs weights 0
        ⟨MoECombine.row (combineParams cfg) thread,hr⟩ ⟨MoECombine.col (combineParams cfg) thread,hc⟩ ∧
      right=expertMatrix cfg scores0 scores1 inputs weights 1
        ⟨MoECombine.row (combineParams cfg) thread,hr⟩ ⟨MoECombine.col (combineParams cfg) thread,hc⟩ := by
  obtain ⟨hr,hc,hi,canonicalA,canonicalB,_⟩:=HistoryTrace.address_valid_active_accesses (combineParams cfg)
    (combine_address_facts cfg cfgValid) thread d valid left right readA readB write kind
  have events:=input_events_for_data (combineParams cfg) profile localInitial e w.rf w.co w.sc
    thread d valid dataFinal left right readA readB write kind
  refine ⟨hr,hc,?_,?_⟩
  · obtain ⟨id,event⟩:=events.1
    rw [canonicalA] at event
    exact actual_history_combine_scalar_value cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial expertsInitial localInitial routingExecution expertsExecution e routingFound expertsFound snapshotFound
      thread 0 (by decide) ⟨row (combineParams cfg) thread,hr⟩ ⟨col (combineParams cfg) thread,hc⟩
      left id 25 hi event
  · obtain ⟨id,event⟩:=events.2
    rw [canonicalB] at event
    exact actual_history_combine_scalar_value cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial expertsInitial localInitial routingExecution expertsExecution e routingFound expertsFound snapshotFound
      thread 1 (by decide) ⟨row (combineParams cfg) thread,hr⟩ ⟨col (combineParams cfg) thread,hc⟩
      right id 26 hi event

#print axioms actual_history_combine_scalar_value
#print axioms actual_history_combine_input_values
end MoEPipeline
