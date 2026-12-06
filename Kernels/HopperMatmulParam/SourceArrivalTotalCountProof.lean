import Kernels.HopperMatmulParam.SourceWaitPhaseLowerBoundProof
namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem graph_producer_stage_arrival_count
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete)
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (positive : 2 ≤ snapshot.entry.tripCount.toNat) (range : snapshot.entry.tripCount.toNat ≤ 2^27)
    (stage : Fin 2) :
    (sourceObjectArrivals (w.graph e) (stageObject stage)
      (e.execution.finalState (coord p 0)).events).length=
        (snapshot.entry.tripCount.toNat+1-stage.val)/2 := by
  have producer : producerFlag p (coord p 0)=true := by
    apply (producer_iff_thread_zero p (coord p 0)).mpr
    rfl
  obtain ⟨log,tests,generations,erasure⟩:=
    snapshot.source_generation_log matrixA matrixB pre (complete (coord p 0)) producer positive range
  have events : (e.execution.finalState (coord p 0)).events=snapshot.output.final.events :=
    congrArg MachineState.events snapshot.completedRun
  rw [events,generation_stage_filter_erasure p profile initial e w (coord p 0)
    snapshot.entry.tripCount log _ erasure stage,List.length_map]
  let entries:=generationArrivalLog p (coord p 0) snapshot.entry.tripCount log
  have filtered :
      (entries.filter (fun entry=>decide (entry.1%2=stage.val))).map Prod.fst=
        (List.range' 0 snapshot.entry.tripCount.toNat).filter (fun tile=>decide (tile%2=stage.val)) := by
    rw [←generations,List.filter_map]
    rfl
  have lengths:=congrArg List.length filtered
  simp only [List.length_map] at lengths
  rw [generation_range_filter_stage,List.length_map,List.length_range'] at lengths
  exact lengths

theorem graph_history_arrivals_le_source_total
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (object : PhysicalByte) (index : Nat)
    (bound : index ≤ (w.mbarriers.history object).length) :
    barrierHistoryArrivals (w.graph e) w.mbarriers object index ≤
      (sourceObjectArrivals (w.graph e) object (e.execution.finalState (coord p 0)).events).length := by
  have total : barrierHistoryArrivals (w.graph e) w.mbarriers object
      (w.mbarriers.history object).length=
        (sourceObjectArrivals (w.graph e) object (e.execution.finalState (coord p 0)).events).length := by
    rw [graph_history_arrivals_prefix_length p profile initial matrixA matrixB pre e w complete object
      (w.mbarriers.history object).length,List.take_length]
    change (historySourceArrivals (w.graph e) w.mbarriers object).length=_
    rw [graph_history_source_arrivals_equal p profile initial matrixA matrixB pre e w constraints complete admission object]
  rw [←total]
  exact barrier_history_arrivals_monotone (w.graph e) w.mbarriers object bound

/-- Last-two-tile waits have no future refill for an upper bound. Instead,
the exact finite total of real arrivals bounds every history historyBound. -/
theorem graph_last_tiles_wait_phase_upper_bound
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ())
    (snapshot : RawExecutionSnapshot p initial profile (coord p 0)
      (e.execution.oracle (coord p 0)) (e.execution.steps (coord p 0)))
    (positive : 2 ≤ snapshot.entry.tripCount.toNat) (range : snapshot.entry.tripCount.toNat ≤ 2^27)
    (thread : ThreadCoord (geometry p)) (counter : BitVec 32)
    (inside : counter.toNat<snapshot.entry.tripCount.toNat)
    (last : snapshot.entry.tripCount.toNat ≤ counter.toNat+2)
    (id : Nat) (object : PhysicalByte) (index : Nat)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).mbarrier? id=some (successfulAcquireRecord p thread counter)) :
    w.mbarriers.selectedPhase id ≤ counter.toNat/2 := by
  obtain ⟨record,recordHere,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
  have recordEq:=Option.some.inj (recordHere.symm.trans found)
  rw [recordEq] at layout
  change (memory p initial).layout (objectAddress p thread (stageIndex counter))=some object at layout
  rw [barrier_object_layout] at layout
  have objectEq : object=stageObject (stageIndex counter):=(Option.some.inj layout).symm
  obtain ⟨state,active,pending,completed,balance,alternatives⟩:=
    graph_barrier_successful_wait_arrival_balance p profile initial matrixA matrixB pre e w constraints complete
      object index id (successfulAcquireRecord p thread counter)
      ⟨.primary,.parity (phaseWord counter),true,none⟩ position found rfl rfl rfl
  have historyBound:=graph_history_arrivals_le_source_total p profile initial matrixA matrixB pre e w constraints complete
    admission object index (Nat.le_of_lt (List.getElem?_eq_some_iff.mp position).1)
  rw [objectEq,graph_producer_stage_arrival_count p profile initial matrixA matrixB pre e w complete snapshot positive range
    (stageIndex counter)] at historyBound
  change barrierHistoryArrivals (w.graph e) w.mbarriers (stageObject (stageIndex counter)) index ≤
    (snapshot.entry.tripCount.toNat+1-counter.toNat%2)/2 at historyBound
  rw [objectEq] at balance
  omega

#print axioms graph_producer_stage_arrival_count
#print axioms graph_history_arrivals_le_source_total
#print axioms graph_last_tiles_wait_phase_upper_bound
end HopperMatmulParam
