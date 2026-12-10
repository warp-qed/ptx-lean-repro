import Kernels.MoEPipeline.HistoryLocalReadProof
import Kernels.MoERouting.ProducedInputProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem actual_history_routing_score_value (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (localInitial : InitialMemory) (e : ObservedExecution (MoERouting.kernel (routingParams cfg) profile localInitial))
    (snapshotFound : trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (MoERouting.geometry (routingParams cfg)))
    (buffer : MoERouting.Buffer) (input : MoERouting.allocation buffer=0 ∨ MoERouting.allocation buffer=1)
    (values : Fin cfg.arena.n.toNat → ℝ)
    (initialBytes : ∀ i : Fin cfg.arena.n.toNat,∀ j : Fin 4,
      initial ⟨MoERouting.allocation buffer,4*i.val+j.val⟩=realBytes .f32 (values i) j)
    (i : Fin cfg.arena.n.toNat) (value : ℝ) (clock : Nat)
    (eventExists : ∃ id,(e.toGraph w.rf w.co w.sc).event? id=some
      (MoERouting.inputEvent (routingParams cfg) thread clock
        (MoERouting.bufferAccess (routingParams cfg) buffer i (realBytes .f32 value)
          ((routing_address_facts cfg valid).noWrap buffer)))) : value=values i := by
  obtain ⟨id,event⟩:=eventExists
  have bounded:=(List.getElem?_eq_some_iff.mp event).1
  let localId : Fin e.events.length:=⟨id,bounded⟩
  apply represented_real_unique .f32 (realBytes .f32 value) value (values i) (realBytes_represents _ _)
  intro j
  have reading:=MoERouting.HistoryTrace.address_input_event_byte (routingParams cfg) (routing_address_facts cfg valid)
    profile localInitial e w.rf w.co w.sc thread buffer i (realBytes .f32 value) clock id event j
  have region : IsReadOnlyInputByte ⟨MoERouting.allocation buffer,4*i.val+j.val⟩ := by
    unfold IsReadOnlyInputByte
    rcases input with zero | one
    · exact Or.inl zero
    · exact Or.inr (Or.inl one)
  have byte:=actual_history_snapshot_readonly_value cfg profile valid trace complete w checks
    0 ⟨MoERouting.kernel (routingParams cfg) profile localInitial,e⟩ snapshotFound localId
    ⟨MoERouting.allocation buffer,4*i.val+j.val⟩ region (realBytes .f32 value j) reading
  exact byte.trans (initialBytes i j)

/-- The original mathematical scores determine the actual branch operands
in a raw Routing snapshot using the SAME common graph's read laws. -/
theorem actual_history_routing_input_values (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (score0Bytes : ∀ i : Fin cfg.arena.n.toNat,∀ j : Fin 4,initial ⟨0,4*i.val+j.val⟩=realBytes .f32 (scores0 i) j)
    (score1Bytes : ∀ i : Fin cfg.arena.n.toNat,∀ j : Fin 4,initial ⟨1,4*i.val+j.val⟩=realBytes .f32 (scores1 i) j)
    (localInitial : InitialMemory) (e : ObservedExecution (MoERouting.kernel (routingParams cfg) profile localInitial))
    (snapshotFound : trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile localInitial,e⟩)
    (localComplete : e.execution.Complete)
    (thread : ThreadCoord (MoERouting.geometry (routingParams cfg))) (d : MoERouting.ThreadData)
    (dataValid : d.valid (routingParams cfg) thread)
    (answers : d.launchAndQueries (routingParams cfg) (e.execution.oracle thread))
    (dataFinal : e.execution.finalState thread=d.final (routingParams cfg) thread)
    (left right : ℝ) (read0 read1 write : MemoryAccess SymbolicByte)
    (kind : d.outcome=.active left right read0 read1 write) :
    ∃ hi : MoERouting.index (routingParams cfg) thread<cfg.arena.n.toNat,
      left=scores0 ⟨MoERouting.index (routingParams cfg) thread,hi⟩ ∧
      right=scores1 ⟨MoERouting.index (routingParams cfg) thread,hi⟩ := by
  obtain ⟨hi,canonical0,canonical1,_⟩:=MoERouting.HistoryTrace.address_active_accesses (routingParams cfg)
    (routing_address_facts cfg valid) profile localInitial e localComplete thread d dataValid answers
    left right read0 read1 write kind
  have events:=MoERouting.complete_input_events_for_data (routingParams cfg) profile localInitial e
    w.rf w.co w.sc thread d dataValid dataFinal left right read0 read1 write kind
  refine ⟨hi,?_,?_⟩
  · apply actual_history_routing_score_value cfg profile valid trace complete w checks localInitial e snapshotFound
      thread .score0 (Or.inl rfl) scores0 score0Bytes
      ⟨MoERouting.index (routingParams cfg) thread,hi⟩ left 13
    obtain ⟨id,found⟩:=events.1
    rw [canonical0] at found
    exact ⟨id,found⟩
  · apply actual_history_routing_score_value cfg profile valid trace complete w checks localInitial e snapshotFound
      thread .score1 (Or.inr rfl) scores1 score1Bytes
      ⟨MoERouting.index (routingParams cfg) thread,hi⟩ right 15
    obtain ⟨id,found⟩:=events.2
    rw [canonical1] at found
    exact ⟨id,found⟩

/-- Every covered token has a real common-graph Routing store whose bytes
equal the original score comparison. No local Consistent is supplied. -/
theorem actual_history_routing_producer (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (score0Bytes : ∀ i : Fin cfg.arena.n.toNat,∀ j : Fin 4,initial ⟨0,4*i.val+j.val⟩=realBytes .f32 (scores0 i) j)
    (score1Bytes : ∀ i : Fin cfg.arena.n.toNat,∀ j : Fin 4,initial ⟨1,4*i.val+j.val⟩=realBytes .f32 (scores1 i) j)
    (localInitial : InitialMemory) (e : ObservedExecution (MoERouting.kernel (routingParams cfg) profile localInitial))
    (snapshotFound : trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile localInitial,e⟩)
    (thread : ThreadCoord (MoERouting.geometry (routingParams cfg)))
    (hi : MoERouting.index (routingParams cfg) thread<cfg.arena.n.toNat) :
    ∃ write,∀ j : Fin 4,(w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write
      ⟨2,4*MoERouting.index (routingParams cfg) thread+j.val⟩
      (integerBytes 4 (MoERouting.routeWord (scores0 ⟨MoERouting.index (routingParams cfg) thread,hi⟩)
        (scores1 ⟨MoERouting.index (routingParams cfg) thread,hi⟩)) j) := by
  have member : (⟨MoERouting.kernel (routingParams cfg) profile localInitial,e⟩ : SequentialSnapshot)∈trace.snapshots :=
    List.mem_iff_getElem?.mpr ⟨0,snapshotFound⟩
  have localComplete:=trace.snapshot_complete _ member complete
  obtain ⟨d,left,right,read0,read1,write,dataValid,answers,dataFinal,kind⟩:=
    MoERouting.HistoryTrace.address_completed_active_data (routingParams cfg) (routing_address_facts cfg valid)
      profile localInitial e localComplete thread hi
  obtain ⟨_,leftEq,rightEq⟩:=actual_history_routing_input_values cfg profile valid trace complete w checks
    scores0 scores1 score0Bytes score1Bytes localInitial e snapshotFound localComplete thread d dataValid answers
    dataFinal left right read0 read1 write kind
  obtain ⟨localIndex,event,writes⟩:=MoERouting.HistoryTrace.address_output_event_for_data (routingParams cfg)
    (routing_address_facts cfg valid) profile localInitial e localComplete w.rf w.co w.sc
    thread d dataValid answers dataFinal left right read0 read1 write kind
  have bounded:=(List.getElem?_eq_some_iff.mp event).1
  let localId : Fin e.events.length:=⟨localIndex,bounded⟩
  refine ⟨trace.offset 0+localIndex,?_⟩
  intro j
  apply (historyMemoryPlan.graph_source_at_stage trace w.rf w.co w.sc 0 _ snapshotFound localId _ _).mpr
  refine ⟨⟨2,4*MoERouting.index (routingParams cfg) thread+j.val⟩,?_,?_⟩
  · exact history_buffer_resolves trace 0 2 _
  · simpa only [leftEq,rightEq] using writes j

#print axioms actual_history_routing_score_value
#print axioms actual_history_routing_input_values
#print axioms actual_history_routing_producer
end MoEPipeline
