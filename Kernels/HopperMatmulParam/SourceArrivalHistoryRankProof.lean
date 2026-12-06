import Kernels.HopperMatmulParam.SourceArrivalHistoryBijectionProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- On the actual completed graph, counting arrive records is exactly
counting entries retained by the source-arrival projection. -/
theorem graph_arrival_delta_projection
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (id : Nat) :
    barrierArrivalDelta (w.graph e) id=
      (historySourceArrival (w.graph e) id).toList.length := by
  cases found : (w.graph e).mbarrier? id with
  | none=>
    cases projected : historySourceArrival (w.graph e) id with
    | none=>simp [barrierArrivalDelta,found,projected]
    | some arrival=>
      obtain ⟨event,here,project⟩:=history_source_arrival_some (w.graph e) id arrival projected
      have barrierHere:=(graph_source_arrival_data p profile initial matrixA matrixB pre e w complete id event
        arrival.1 arrival.2 here project).2.2
      rw [found] at barrierHere
      cases barrierHere
  | some record=>
    rcases graph_mbarrier_record_shape p profile initial matrixA matrixB pre e w complete id record found with
      ⟨thread,point,here,shape⟩ | completion
    · cases shape <;> simp [barrierArrivalDelta,found,historySourceArrival,here,sourceArrival?]
    · obtain ⟨bytes,operation,semantics,scope⟩:=completion
      have empty : historySourceArrival (w.graph e) id=none := by
        cases projected : historySourceArrival (w.graph e) id with
        | none=>rfl
        | some arrival=>
          obtain ⟨event,here,project⟩:=history_source_arrival_some (w.graph e) id arrival projected
          obtain ⟨point,arrive,barrierHere⟩:=graph_source_arrival_data
            p profile initial matrixA matrixB pre e w complete id event arrival.1 arrival.2 here project
          have same:=Option.some.inj (found.symm.trans barrierHere)
          rw [←same,operation] at arrive
          cases arrive
      simp [barrierArrivalDelta,found,operation,empty]

theorem graph_history_arrivals_prefix_length
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (object : PhysicalByte) (index : Nat) :
    barrierHistoryArrivals (w.graph e) w.mbarriers object index=
      (((w.mbarriers.history object).take index).filterMap
        (historySourceArrival (w.graph e))).length := by
  induction index with
  | zero=>rfl
  | succ index ih=>
    rw [barrierHistoryArrivals,ih,List.take_add_one,List.filterMap_append,List.length_append]
    cases lookup : (w.mbarriers.history object)[index]? with
    | none=>simp [lookup]
    | some id=>
      simp only [lookup,Option.toList_some,List.filterMap_cons,List.filterMap_nil]
      rw [graph_arrival_delta_projection p profile initial matrixA matrixB pre e w complete id]
      cases historySourceArrival (w.graph e) id <;> simp

/-- Lookup at the actual arrival ordinal, prior to source/history equality.
No list-enumeration order is substituted for PTX memory causality. -/
theorem graph_history_arrival_at_rank
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (object : PhysicalByte) (index id : Nat)
    (arrival : ProgramPoint×MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (projected : historySourceArrival (w.graph e) id=some arrival) :
    (historySourceArrivals (w.graph e) w.mbarriers object)[
      barrierHistoryArrivals (w.graph e) w.mbarriers object index]?=some arrival := by
  have inside:=(List.getElem?_eq_some_iff.mp position).1
  have value:=(List.getElem?_eq_some_iff.mp position).2
  have split:=(List.take_append_drop index (w.mbarriers.history object)).symm
  rw [List.drop_eq_getElem_cons inside,value] at split
  have projection :
      historySourceArrivals (w.graph e) w.mbarriers object=
        (((w.mbarriers.history object).take index).filterMap (historySourceArrival (w.graph e)))++
        arrival::(((w.mbarriers.history object).drop (index+1)).filterMap
          (historySourceArrival (w.graph e))) := by
    unfold historySourceArrivals
    conv_lhs=>rw [split]
    simp [List.filterMap_append,projected]
  rw [graph_history_arrivals_prefix_length p profile initial matrixA matrixB pre e w complete object index,projection,
    List.getElem?_append_right (Nat.le_refl _)]
  simp

/-- An actual arrive's primary phase indexes its exact entry in the actual
producer's per-object source arrival list. This discharges source/history
ordinal agreement without any parameter-oracle premise. -/
theorem graph_arrival_primary_source_rank
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (object : PhysicalByte) (index id : Nat)
    (point : ProgramPoint) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩)
    (operation : record.operation=.update (.arrive 1 false 2304 false) none) :
    ∃ state : MBarrierCounts,(w.mbarriers.state object index).active=some state ∧
      (sourceObjectArrivals (w.graph e) object
        (e.execution.finalState (coord p 0)).events)[state.primary]?=some (point,record) := by
  have barrierHere : (w.graph e).mbarrier? id=some record := by simp [ExecutionGraph.mbarrier?,found]
  obtain ⟨state,active,pending,rank,epoch⟩:=
    graph_barrier_arrival_phase_is_history_ordinal p profile initial matrixA matrixB pre e w constraints complete
      object index id record position barrierHere operation
  have project : historySourceArrival (w.graph e) id=some (point,record) := by
    simp [historySourceArrival,found,sourceArrival?,operation]
  have here:=graph_history_arrival_at_rank p profile initial matrixA matrixB pre e w complete object index id
    (point,record) position project
  rw [graph_history_source_arrivals_equal p profile initial matrixA matrixB pre e w constraints complete admission object] at here
  exact ⟨state,active,by simpa only [rank] using here⟩

theorem graph_source_rank_determines_arrival_phase
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (object : PhysicalByte) (index id ordinal : Nat)
    (point : ProgramPoint) (record : MBarrierRecord)
    (position : ExecutionGraph.mbarrierPosition w.mbarriers object index id)
    (found : (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩)
    (operation : record.operation=.update (.arrive 1 false 2304 false) none)
    (sourceRank : (sourceObjectArrivals (w.graph e) object
      (e.execution.finalState (coord p 0)).events)[ordinal]?=some (point,record)) :
    ∃ state : MBarrierCounts,(w.mbarriers.state object index).active=some state ∧
      state.primary=ordinal := by
  obtain ⟨state,active,rank⟩:=graph_arrival_primary_source_rank
    p profile initial matrixA matrixB pre e w constraints complete admission object index id point record position found operation
  have ordered:=source_object_arrivals_ordered p profile initial matrixA matrixB pre e w complete admission object
  have nodup:=source_arrivals_nodup_of_ordered _ ordered
  have equal:=nodup.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp rank).1
    (rank.trans sourceRank.symm)
  exact ⟨state,active,equal⟩

#print axioms graph_arrival_delta_projection
#print axioms graph_history_arrivals_prefix_length
#print axioms graph_history_arrival_at_rank
#print axioms graph_arrival_primary_source_rank
#print axioms graph_source_rank_determines_arrival_phase
end HopperMatmulParam
