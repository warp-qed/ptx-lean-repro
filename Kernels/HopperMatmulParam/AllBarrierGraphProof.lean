import Kernels.HopperMatmulParam.ProgramMBarrierShapeGraphProof
import Kernels.HopperMatmulParam.NonprogramBarrierOutputProof

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

private theorem actual_mbarrier_origin (g : ExecutionGraph SymbolicByte)
    (id : Nat) (record : MBarrierRecord) (found : g.mbarrier? id=some record) :
    ∃ origin,g.event? id=some ⟨origin,.mbarrier record⟩ := by
  unfold ExecutionGraph.mbarrier? at found
  cases here : g.event? id with
  | none=>simp [here] at found
  | some event=>
    rcases event with ⟨origin,kind⟩
    cases kind <;> simp_all

/-- All barrier records on an actual completed observed graph come either
from an explicit program init/arrive/wait, with the init's precise source
identity, or from an actual TMA complete-tx. No consistency or input-value
assumption is used to invent the classification. -/
theorem graph_mbarrier_record_shape (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (complete : e.execution.Complete)
    (id : Nat) (record : MBarrierRecord)
    (found : (w.graph e).mbarrier? id=some record) :
    (∃ (thread : ThreadCoord (geometry p)) (point : ProgramPoint),
      (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩ ∧
        ProgramBarrierShape p thread point record) ∨ CompletionBarrierRecord record := by
  obtain ⟨origin,here⟩:=actual_mbarrier_origin (w.graph e) id record found
  let event : Event SymbolicByte:=⟨origin,.mbarrier record⟩
  have observed : event∈e.events := List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw : event∈e.execution.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at observed
    rcases observed with ((start | raw) | finish) | observer
    · have kinds:=congrArg Event.kind start
      cases kinds
    · exact raw
    · have kinds:=congrArg Event.kind finish
      cases kinds
    · obtain ⟨site,siteHere,eventEq⟩:=List.mem_map.mp observer
      have kinds:=congrArg Event.kind eventEq
      cases kinds
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events at member
  cases origin with
  | program point=>
    have property:=complete_thread_barrier_shape p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)
    exact Or.inl ⟨thread,point,here,property event member point record rfl⟩
  | asynchronous issuer instruction agent slot=>
    have property:=complete_thread_nonprogram_barrier p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)
    exact Or.inr (property event member _ record rfl rfl).1
  | observer launch address=>
    have property:=complete_thread_nonprogram_barrier p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)
    exact Or.inr (property event member _ record rfl rfl).1
  | boundary launch=>
    have property:=complete_thread_nonprogram_barrier p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
      (e.execution.steps thread) (complete thread)
    exact Or.inr (property event member _ record rfl rfl).1

theorem graph_mbarrier_no_invalidation (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (complete : e.execution.Complete)
    (id : Nat) (record : MBarrierRecord)
    (found : (w.graph e).mbarrier? id=some record) :
    record.operation≠.invalidate := by
  intro invalid
  rcases graph_mbarrier_record_shape p profile initial matrixA matrixB pre e w complete id record found with
    ⟨thread,point,here,shape⟩ | completion
  · cases shape <;> cases invalid
  · obtain ⟨bytes,operation,semantics,scope⟩:=completion
    rw [operation] at invalid
    cases invalid

/-- Any initialization in the entire graph is exactly one of the two
producer instructions, not a later loop operation or an asynchronous effect. -/
theorem graph_mbarrier_initializer_source (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (complete : e.execution.Complete)
    (id : Nat) (record : MBarrierRecord) (layout : MBarrierLayout) (count : Nat)
    (found : (w.graph e).mbarrier? id=some record)
    (operation : record.operation=.initialize layout count) :
    ∃ (thread : ThreadCoord (geometry p)) (stage : Fin 2),
      producerFlag p thread=true ∧
      (w.graph e).event? id=some
        ⟨.program ⟨(geometry p).threadId thread,8+stage.val,0,0⟩,
          .mbarrier ⟨objectAddress p thread stage,.relaxed,.cta,.initialize .v0 1⟩⟩ := by
  rcases graph_mbarrier_record_shape p profile initial matrixA matrixB pre e w complete id record found with
    ⟨thread,point,here,shape⟩ | completion
  · cases shape with
    | «initialize» stage producer identity=>
      rw [identity] at here
      exact ⟨thread,stage,producer,here⟩
    | arrive stage producer identity=>cases operation
    | wait counter success=>cases operation
  · obtain ⟨bytes,updated,semantics,scope⟩:=completion
    rw [updated] at operation
    cases operation

#print axioms graph_mbarrier_record_shape
#print axioms graph_mbarrier_no_invalidation
#print axioms graph_mbarrier_initializer_source

/-- Every actual complete-tx is asynchronous, rather than a fabricated
observer/boundary control or an explicit source instruction. This supplies
the original BulkCompletionProtocol.provenance premise. -/
theorem graph_complete_tx_has_async_origin
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (complete : e.execution.Complete) (id : Nat) (record : MBarrierRecord) (bytes : Nat)
    (found : (w.graph e).mbarrier? id=some record)
    (operation : record.operation=.update (.completeTx bytes) none) :
    ∃ event,(w.graph e).event? id=some event ∧
      event.kind=.mbarrier record ∧ event.origin.asyncIdentity?.isSome := by
  obtain ⟨origin,here⟩:=actual_mbarrier_origin (w.graph e) id record found
  let event : Event SymbolicByte:=⟨origin,.mbarrier record⟩
  have observed : event∈e.events:=List.mem_iff_getElem?.mpr ⟨id,here⟩
  have raw : event∈e.execution.events := by
    simp only [ObservedExecution.events,List.mem_append,List.mem_singleton] at observed
    rcases observed with ((start | raw) | finish) | observer
    · have kinds:=congrArg Event.kind start
      cases kinds
    · exact raw
    · have kinds:=congrArg Event.kind finish
      cases kinds
    · obtain ⟨site,siteHere,eventEq⟩:=List.mem_map.mp observer
      have kinds:=congrArg Event.kind eventEq
      cases kinds
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  change event∈(runState p profile initial thread
    (e.execution.oracle thread) (e.execution.steps thread)).events at member
  cases origin with
  | program point=>
    have shape:=complete_thread_barrier_shape p profile initial a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
      event member point record rfl
    cases shape <;> cases operation
  | asynchronous issuer instruction agent slot=>
    exact ⟨event,here,rfl,by rfl⟩
  | observer launch address=>
    have invalid:=(complete_thread_nonprogram_barrier p profile initial a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
      event member _ record rfl rfl).2
    cases invalid
  | boundary launch=>
    have invalid:=(complete_thread_nonprogram_barrier p profile initial a b pre thread
      (e.execution.oracle thread) (e.execution.steps thread) (complete thread)
      event member _ record rfl rfl).2
    cases invalid

#print axioms graph_complete_tx_has_async_origin

end HopperMatmulParam
