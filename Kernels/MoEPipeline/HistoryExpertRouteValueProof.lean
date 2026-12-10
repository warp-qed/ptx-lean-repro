import Kernels.MoEPipeline.HistoryRoutingValueProof
import Kernels.MoEPipeline.HistoryProducedInputProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384

/-- The actual Experts route load consumes the route produced by the
actual Routing launch in the SAME common graph. Neither snapshot is assumed
locally Consistent,and no correct-Oracle or preselected route is supplied. -/
theorem actual_history_experts_route_value (cfg : Config) (profile : MachineProfile)
    (valid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (complete : trace.Complete) (w : ConsistencyWitness)
    (checks : CandidateConstraints (.stream trace historyMemoryPlan) w)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (score0Bytes : ∀ i : Fin cfg.arena.n.toNat,∀ j : Fin 4,initial ⟨0,4*i.val+j.val⟩=realBytes .f32 (scores0 i) j)
    (score1Bytes : ∀ i : Fin cfg.arena.n.toNat,∀ j : Fin 4,initial ⟨1,4*i.val+j.val⟩=realBytes .f32 (scores1 i) j)
    (routingInitial expertsInitial : InitialMemory)
    (routingExecution : ObservedExecution (MoERouting.kernel (routingParams cfg) profile routingInitial))
    (expertsExecution : ObservedExecution (MoEExperts.kernel (expertParams cfg) profile expertsInitial))
    (routingFound : trace.snapshots[0]?=some ⟨MoERouting.kernel (routingParams cfg) profile routingInitial,routingExecution⟩)
    (expertsFound : trace.snapshots[1]?=some ⟨MoEExperts.kernel (expertParams cfg) profile expertsInitial,expertsExecution⟩)
    (thread : ThreadCoord (MoEExperts.geometry (expertParams cfg))) (d : MoEExperts.ThreadData)
    (dataValid : d.valid (expertParams cfg) thread (expertsExecution.execution.oracle thread))
    (dataFinal : expertsExecution.execution.finalState thread=d.final (expertParams cfg) thread)
    (value : BitVec 32) (route : MemoryAccess SymbolicByte)
    (kind : MoEExperts.HasRoute d value route) :
    ∃ hr : MoEExperts.row (expertParams cfg) thread<cfg.arena.n.toNat,
      value=BitVec.ofNat 32 (choices cfg scores0 scores1 ⟨MoEExperts.row (expertParams cfg) thread,hr⟩).val := by
  obtain ⟨hr,canonical⟩:=MoEExperts.HistoryTrace.address_route_access (expertParams cfg)
    (experts_address_facts cfg valid) thread d (expertsExecution.execution.oracle thread) dataValid value route kind
  obtain ⟨localIndex,event⟩:=MoEExperts.route_event_for_data (expertParams cfg) profile expertsInitial expertsExecution
    w.rf w.co w.sc thread d dataValid dataFinal value route kind
  have bounded:=(List.getElem?_eq_some_iff.mp event).1
  let localId : Fin expertsExecution.events.length:=⟨localIndex,bounded⟩
  let reader : SequentialLocatedEvent:=⟨1,⟨MoEExperts.kernel (expertParams cfg) profile expertsInitial,expertsExecution⟩,localId⟩
  let read:=trace.offset 1+localIndex
  have readFound : trace.locate read=some reader:=SequentialTrace.locate_at_stage trace 1 _ expertsFound localId
  have positive : 0<(routingParams cfg).block:=valid.routingGeometry.2.2.2.1
  let token : Fin cfg.arena.n.toNat:=⟨MoEExperts.row (expertParams cfg) thread,hr⟩
  let producerThread:=MoERouting.outputThread (routingParams cfg) positive valid.routingCoverage token
  have indexSame : MoERouting.index (routingParams cfg) producerThread=token.val :=
    MoERouting.output_thread_index (routingParams cfg) positive valid.routingCoverage token
  have active : MoERouting.index (routingParams cfg) producerThread<cfg.arena.n.toNat := by
    rw [indexSame]
    exact token.isLt
  obtain ⟨write,writes⟩:=actual_history_routing_producer cfg profile valid trace complete w checks
    scores0 scores1 score0Bytes score1Bytes routingInitial routingExecution routingFound producerThread active
  have tokenSame : (⟨MoERouting.index (routingParams cfg) producerThread,active⟩ : Fin cfg.arena.n.toNat)=token := Fin.ext indexSame
  have actualWrites (j : Fin 4) : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write
      ⟨2,4*token.val+j.val⟩ (integerBytes 4 (MoERouting.routeWord (scores0 token) (scores1 token)) j) := by
    simpa only [tokenSame,indexSame] using writes j
  have firstWrite:=actualWrites 0
  obtain ⟨operation,record,_⟩:=firstWrite
  change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? write=some operation at record
  rw [historyMemoryPlan.graph_memory] at record
  have located : ∃ writer,trace.locate write=some writer := by
    cases found : trace.locate write with
    | none=>simp [found] at record
    | some writer=>exact ⟨writer,rfl⟩
  obtain ⟨writer,writeFound⟩:=located
  refine ⟨hr,?_⟩
  change value=MoERouting.routeWord (scores0 token) (scores1 token)
  apply integerBytes_injective 4
  intro j
  have actualEvent : (expertsExecution.toGraph w.rf w.co w.sc).event? reader.localId.val=some
      (MoEExperts.inputEvent (expertParams cfg) thread 28
        (MoEExperts.bufferAccess (expertParams cfg) 0 token (integerBytes 4 value)
          (MoEExperts.HistoryTrace.address_buffer_no_wrap (expertParams cfg) (experts_address_facts cfg valid) 0))) := by
    rw [canonical] at event
    exact event
  exact actual_history_experts_route_byte_value cfg profile valid trace complete w checks read write reader writer
    readFound writeFound rfl expertsInitial expertsExecution rfl thread token (integerBytes 4 value) 28
    actualEvent j (integerBytes 4 (MoERouting.routeWord (scores0 token) (scores1 token)) j) (actualWrites j)

#print axioms actual_history_experts_route_value
end MoEPipeline
