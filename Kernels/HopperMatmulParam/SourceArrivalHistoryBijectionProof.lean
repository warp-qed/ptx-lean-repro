import Kernels.HopperMatmulParam.SourceArrivalHistoryProjectionProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem source_arrival_emitter_producer (p : Params)
    (thread : ThreadCoord (geometry p)) (point : ProgramPoint) (record : MBarrierRecord)
    (shape : ProgramBarrierShape p thread point record)
    (operation : record.operation=.update (.arrive 1 false 2304 false) none) :
    producerFlag p thread=true := by
  cases shape with
  | «initialize» stage yes identity=>cases operation
  | arrive stage yes identity=>exact yes
  | wait counter success=>cases operation

/-- Both views contain exactly the same real producer arrival records for
the same physical object. Coverage and uniqueness are checked on the original
graph/witness; no logical arrival is manufactured to fill a source log. -/
theorem graph_history_source_arrivals_mem_iff
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (object : PhysicalByte) (arrival : ProgramPoint×MBarrierRecord) :
    arrival∈historySourceArrivals (w.graph e) w.mbarriers object ↔
      arrival∈sourceObjectArrivals (w.graph e) object
        (e.execution.finalState (coord p 0)).events := by
  constructor
  · intro member
    obtain ⟨id,inHistory,projected⟩:=List.mem_filterMap.mp member
    obtain ⟨index,position⟩:=List.mem_iff_getElem?.mp inHistory
    obtain ⟨event,here,project⟩:=history_source_arrival_some (w.graph e) id arrival projected
    obtain ⟨point,operation,barrierHere⟩:=graph_source_arrival_data
      p profile initial matrixA matrixB pre e w complete id event arrival.1 arrival.2 here project
    have eventEq:=(source_arrival_some_data event arrival.1 arrival.2 project).1
    obtain ⟨record,recordHere,layout,qualifiers⟩:=constraints.mbarriers.entries object index id position
    have recordEq:=Option.some.inj (recordHere.symm.trans barrierHere)
    rw [recordEq] at layout
    have observed : event∈e.events := List.mem_iff_getElem?.mpr ⟨id,here⟩
    have raw:=observed_program_event_in_execution e event arrival.1 observed (by rw [eventEq])
    obtain ⟨thread,rawMember⟩:=(e.execution.event_mem event).mp raw
    change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events at rawMember
    have shape:=(complete_thread_barrier_shape p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)) event rawMember arrival.1 arrival.2 eventEq
    have producer:=source_arrival_emitter_producer p thread arrival.1 arrival.2 shape operation
    have sameThread : thread=coord p 0 :=
      (geometry p).threadId_injective (producer_thread_id p thread producer)
    subst thread
    apply List.mem_filter.mpr
    refine ⟨List.mem_filterMap.mpr ⟨event,rawMember,project⟩,?_⟩
    exact decide_eq_true layout
  · intro member
    obtain ⟨projected,layoutBool⟩:=List.mem_filter.mp member
    have layout : (w.graph e).layout arrival.2.address=some object := of_decide_eq_true layoutBool
    obtain ⟨event,inThread,project⟩:=List.mem_filterMap.mp projected
    have eventEq:=(source_arrival_some_data event arrival.1 arrival.2 project).1
    have raw : event∈e.execution.events := (e.execution.event_mem event).mpr ⟨coord p 0,inThread⟩
    have observed : event∈e.events := by
      simp only [ObservedExecution.events,List.mem_append,List.mem_singleton]
      exact Or.inl (Or.inl (Or.inr raw))
    obtain ⟨id,here⟩:=List.mem_iff_getElem?.mp observed
    have graphHere : (w.graph e).event? id=some event := here
    have barrierHere : (w.graph e).mbarrier? id=some arrival.2 := by
      simp [ExecutionGraph.mbarrier?,graphHere,eventEq]
    obtain ⟨actualObject,index,actualLayout,position⟩:=constraints.mbarriers.covers id arrival.2 barrierHere
    have objects:=Option.some.inj (actualLayout.symm.trans layout)
    subst actualObject
    apply List.mem_filterMap.mpr
    refine ⟨id,List.mem_iff_getElem?.mpr ⟨index,position⟩,?_⟩
    simpa [historySourceArrival,graphHere] using project

theorem source_arrivals_nodup_of_ordered (arrivals : List (ProgramPoint×MBarrierRecord))
    (ordered : arrivals.Pairwise SourceArrivalBefore) : arrivals.Nodup := by
  apply ordered.imp
  intro first second before equal
  subst second
  exact (Nat.lt_irrefl _) before

/-- The complete ordered source list is identical to the opaque history's
arrival projection, not merely a set with possible omissions or duplicates.
This is the source/history bridge needed to assign a tile's barrier ordinal. -/
theorem graph_history_source_arrivals_equal
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (constraints : CandidateConstraints e w) (complete : e.execution.Complete)
    (admission : checkFoundationProgram program=.ok ()) (object : PhysicalByte) :
    historySourceArrivals (w.graph e) w.mbarriers object=
      sourceObjectArrivals (w.graph e) object
        (e.execution.finalState (coord p 0)).events := by
  have history:=graph_history_source_arrivals_ordered p profile initial matrixA matrixB pre e w constraints complete object
  have source:=source_object_arrivals_ordered p profile initial matrixA matrixB pre e w complete admission object
  have perm:=(List.perm_ext_iff_of_nodup
    (source_arrivals_nodup_of_ordered _ history) (source_arrivals_nodup_of_ordered _ source)).mpr
      (graph_history_source_arrivals_mem_iff p profile initial matrixA matrixB pre e w constraints complete object)
  apply List.Perm.eq_of_pairwise _ history source perm
  intro first second firstMem secondMem forward backward
  exact False.elim (Nat.lt_asymm forward backward)

#print axioms graph_history_source_arrivals_mem_iff
#print axioms source_arrivals_nodup_of_ordered
#print axioms graph_history_source_arrivals_equal
end HopperMatmulParam
