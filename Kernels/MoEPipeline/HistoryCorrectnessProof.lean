import Kernels.MoEPipeline.HistorySnapshotProof

namespace MoEPipeline
open PTX.Model
variable {initial final : InitialMemory}
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32768

/-- The actual common candidate satisfies the original mathematical output
specification. All three snapshots are raw actual executions;the SAME
common22 witness constrains all reads,writes and the final Observer. -/
theorem actual_history_final_spec_of_same_witness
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
    : FinalSpec cfg scores0 scores1 inputs weights (ExecutionContext.stream trace historyMemoryPlan).observe := by
  intro r c j
  obtain ⟨write,writes⟩:=actual_history_output_cell_producer
    cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial expertsInitial localInitial routingExecution expertsExecution e routingFound expertsFound snapshotFound r c
  let delta:=4*(r.val*cfg.arena.h.toNat+c.val)+j.val
  let byte : PhysicalByte:=⟨9,delta⟩
  let value:=realBytes .f32 (finalMatrix cfg scores0 scores1 inputs weights r c) j
  have written : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write byte value:=writes j
  have retainedWritten:=written
  obtain ⟨operation,record,_⟩:=written
  change (historyMemoryPlan.graph trace w.rf w.co w.sc).memory? write=some operation at record
  rw [historyMemoryPlan.graph_memory] at record
  have located : ∃ writer,trace.locate write=some writer := by
    cases found : trace.locate write with
    | none=>simp [found] at record
    | some writer=>exact ⟨writer,rfl⟩
  obtain ⟨writer,writeFound⟩:=located
  have bounded : delta<cfg.arena.byteLength output := by
    change 4*(r.val*cfg.arena.h.toNat+c.val)+j.val<4*cfg.arena.n.toNat*cfg.arena.h.toNat
    have rb:=r.isLt
    have cb:=c.isLt
    have jb:=j.isLt
    nlinarith
  let offset:=BitVec.ofNat 64 ((cfg.arena.pointer output).toNat+delta)
  have allocated : (MoECombine.memory (combineParams cfg)).layout ⟨.global cfg.arena.device,offset⟩=some byte := by
    change cfg.arena.globalLayout ⟨.global cfg.arena.device,offset⟩=some byte
    exact cfg.arena.layout_buffer_byte cfgValid.arenaValid output delta bounded
  have cover:=e.domain.covers cfg.arena.device offset byte allocated
  obtain ⟨site,member,physical⟩:=List.mem_map.mp cover
  let snapshot : SequentialSnapshot:=⟨MoECombine.kernel (combineParams cfg) profile localInitial,e⟩
  have inObserver : observerEvent snapshot.launch site (e.observed site.physical)∈e.observerEvents :=
    List.mem_map.mpr ⟨site,member,rfl⟩
  have inEvents : observerEvent snapshot.launch site (e.observed site.physical)∈e.events :=
    List.mem_append_right _ inObserver
  obtain ⟨localIndex,event⟩:=List.mem_iff_getElem?.mp inEvents
  have eventData:=List.getElem?_eq_some_iff.mp event
  let localId : Fin e.events.length:=⟨localIndex,eventData.1⟩
  let reader : SequentialLocatedEvent:=⟨2,snapshot,localId⟩
  let read:=trace.offset 2+localIndex
  have readFound : trace.locate read=some reader:=SequentialTrace.locate_at_stage trace 2 snapshot snapshotFound localId
  have kind : reader.event=observerEvent reader.snapshot.launch site
      (reader.snapshot.observed.observed site.physical):=eventData.2
  have regions:=actual_history_stage_write_regions cfg profile cfgValid trace complete w.rf w.co w.sc
    write writer writeFound byte value retainedWritten
  have ordered : writer.stage≤reader.stage := by
    change writer.stage≤2
    rcases regions with ⟨_,_⟩ | ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  have atSite : (w.graph (.stream trace historyMemoryPlan)).toByteGraph.writes write site.physical value := by
    rw [physical]
    exact retainedWritten
  have actualValue:=actual_history_observer_value_after_writer cfg profile cfgValid trace complete w checks
    write read writer reader writeFound readFound ordered site member kind value atSite
  change e.observed site.physical=value at actualValue
  rw [physical] at actualValue
  have length : trace.snapshots.length=3 := by
    have same:=congrArg List.length trace.snapshots_launches
    simpa [stages] using same
  change historyMemoryPlan.imageBefore trace trace.snapshots.length byte=value
  rw [length,show 3=2+1 from rfl,historyMemoryPlan.imageBefore_succ trace 2 snapshot snapshotFound]
  rw [historyMemoryPlan.exportImage_allocated history_plan_noncollapsing trace 2 snapshot
    (historyMemoryPlan.imageBefore trace 2) cfg.arena.device offset byte byte allocated
    (history_buffer_resolves trace 2 output delta)]
  exact (e.observe_allocated cfg.arena.device offset byte allocated).trans actualValue

/-- Universal functional correctness for the unified stream Consistent
predicate and original InitialSpec. This theorem does not claim existence
of a common witness or termination of every run. -/
theorem actual_history_universal_correctness (cfg : Config) (profile : MachineProfile)
    (cfgValid : cfg.Valid) (trace : SequentialTrace (stages cfg profile) initial final)
    (scores0 scores1 : Fin cfg.arena.n.toNat → ℝ)
    (inputs : Fin cfg.arena.n.toNat → Fin cfg.arena.d.toNat → ℝ)
    (weights : Fin 2 → Fin cfg.arena.d.toNat → Fin cfg.arena.h.toNat → ℝ)
    (initialSpec : InitialSpec cfg scores0 scores1 inputs weights initial)
    (consistent : Consistent (.stream trace historyMemoryPlan)) (complete : trace.Complete) :
    FinalSpec cfg scores0 scores1 inputs weights (ExecutionContext.stream trace historyMemoryPlan).observe := by
  obtain ⟨w,checks⟩:=consistent.context_witness
  obtain ⟨routingInitial,routingExecution,routingFound⟩:=actual_history_routing_snapshot cfg profile trace
  obtain ⟨expertsInitial,expertsExecution,expertsFound⟩:=actual_history_experts_snapshot cfg profile trace
  obtain ⟨localInitial,e,snapshotFound⟩:=actual_history_combine_snapshot cfg profile trace
  exact actual_history_final_spec_of_same_witness
    cfg profile cfgValid trace complete w checks scores0 scores1 inputs weights initialSpec routingInitial expertsInitial localInitial routingExecution expertsExecution e routingFound expertsFound snapshotFound

#print axioms actual_history_final_spec_of_same_witness
#print axioms actual_history_universal_correctness
end MoEPipeline
