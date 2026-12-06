import Kernels.HopperMatmulParam.AllBarrierGraphProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem producer_thread_id (p : Params) (thread : ThreadCoord (geometry p))
    (producer : producerFlag p thread=true) :
    (geometry p).threadId thread=(geometry p).threadId (coord p 0) := by
  obtain ⟨hx,hy,hz,ly,lz⟩:=unit_coordinates p thread
  have zero:=(producer_iff_thread_zero p thread).mp producer
  have blocks : thread.block=(coord p 0).block := by
    apply Coord3.linear_injective
    simp [Coord3.linear,hx,hy,hz,coord]
  have locals : thread.localThread=(coord p 0).localThread := by
    apply Coord3.linear_injective
    simp [Coord3.linear,zero,ly,lz,coord]
  cases thread with
  | mk block localThread=>
    change block=(coord p 0).block at blocks
    change localThread=(coord p 0).localThread at locals
    cases blocks
    cases locals
    rfl

/-- Every arrive comes from the actual producer, retains its source object,
and has a genuine program point. No thread is assigned by an execution
witness or by a desired phase number. -/
theorem graph_mbarrier_arrival_source (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (complete : e.execution.Complete)
    (id : Nat) (record : MBarrierRecord) (count tx : Nat) (drop noComplete : Bool)
    (token : Option (BitVec 64))
    (found : (w.graph e).mbarrier? id=some record)
    (operation : record.operation=.update (.arrive count drop tx noComplete) token) :
    ∃ (thread : ThreadCoord (geometry p)) (stage : Fin 2) (instruction : Nat),
      producerFlag p thread=true ∧
      (w.graph e).event? id=some
        ⟨.program ⟨(geometry p).threadId thread,instruction,0,0⟩,
          .mbarrier ⟨objectAddress p thread stage,.release,.cta,
            .update (.arrive 1 false 2304 false) none⟩⟩ := by
  rcases graph_mbarrier_record_shape p profile initial matrixA matrixB pre e w complete id record found with
    ⟨thread,point,here,shape⟩ | completion
  · cases shape with
    | «initialize» stage producer identity=>cases operation
    | arrive stage producer identity=>
      rw [identity] at here
      exact ⟨thread,stage,point.instruction,producer,here⟩
    | wait counter success=>cases operation
  · obtain ⟨bytes,updated,semantics,scope⟩:=completion
    rw [updated] at operation
    cases operation

theorem graph_mbarrier_arrival_producer_point (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (complete : e.execution.Complete)
    (id : Nat) (record : MBarrierRecord) (count tx : Nat) (drop noComplete : Bool)
    (token : Option (BitVec 64))
    (found : (w.graph e).mbarrier? id=some record)
    (operation : record.operation=.update (.arrive count drop tx noComplete) token) :
    ∃ instruction,(w.graph e).programPoint id=
      some ⟨(geometry p).threadId (coord p 0),instruction,0,0⟩ := by
  obtain ⟨thread,stage,instruction,producer,here⟩:=
    graph_mbarrier_arrival_source p profile initial matrixA matrixB pre e w complete id record count tx drop noComplete token
      found operation
  refine ⟨instruction,?_⟩
  have point : (w.graph e).programPoint id=
      some ⟨(geometry p).threadId thread,instruction,0,0⟩ := by
    simp [ExecutionGraph.programPoint,here,Event.programPoint,EventOrigin.programPoint]
  rw [producer_thread_id p thread producer] at point
  exact point

#print axioms producer_thread_id
#print axioms graph_mbarrier_arrival_source
#print axioms graph_mbarrier_arrival_producer_point
end HopperMatmulParam
