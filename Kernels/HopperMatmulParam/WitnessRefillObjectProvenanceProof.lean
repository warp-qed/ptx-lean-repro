import Kernels.HopperMatmulParam.WitnessTransferObjectCompletionProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

theorem copy_object_completion_at_event
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness) (finished : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) (clock : Nat) (map : TensorMap2D) (barrier : ByteAddress)
    (issue complete id : Nat)
    (sourceHere : (w.graph e).event? complete = some (copyObjectEvent p thread clock map barrier))
    (own : (w.graph e).bulkCompleteTxOf issue complete)
    (actualHere : (w.graph e).event? id = some (copyObjectEvent p thread clock map barrier)) :
    ∃ source, (w.graph e).bulkCompleteTxOf source id := by
  have equal := graph_source_unique_async_origins p profile initial a b pre e finished w
    complete id _ _ ((geometry p).threadId thread) clock 0 (2*map.elements+1)
    sourceHere actualHere rfl rfl
  exact ⟨issue,by rw [←equal]; exact own⟩

theorem matrix_refill_object_provenance
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (w : ConsistencyWitness) (thread : ThreadCoord (geometry p))
    (index : Nat) (counter tripCount : BitVec 32) (producer : Bool) (entry : MachineState)
    (snapshot : IterationSnapshot p initial profile thread
      ((matrixObserved p profile initial a b pre).execution.oracle thread) index counter tripCount producer entry)
    (added : List (Event SymbolicByte))
    (log : RefillObjectLog p initial thread ((matrixObserved p profile initial a b pre).execution.oracle thread)
      counter tripCount producer snapshot.computed.final snapshot.refilled added)
    (event : Event SymbolicByte) (id : Nat) (record : MBarrierRecord) (bytes : Nat)
    (member : event ∈ added)
    (here : (w.graph (matrixObserved p profile initial a b pre)).event? id = some event)
    (kind : event.kind = .mbarrier record)
    (operation : record.operation = .update (.completeTx bytes) none) :
    ∃ issue, (w.graph (matrixObserved p profile initial a b pre)).bulkCompleteTxOf issue id := by
  let e := matrixObserved p profile initial a b pre
  have complete := matrix_observed_complete p profile initial a b pre
  have refilledInThread := snapshot.refill_events_in_thread p profile initial e (kernel_admitted p profile initial)
    complete thread index counter tripCount producer entry
  cases log with
  | inactive flag same => cases member
  | active flag first second firstEq aTransfer bTransfer mapA mapB barrierA barrierB aEvents bEvents =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · have records := EventKind.mbarrier.inj kind
      rw [←records] at operation
      cases operation
    · have secondInThread : second.events ⊆ e.execution.threadEvents thread :=
        fun event member => refilledInThread (bTransfer.events_subset member)
      obtain ⟨actualMap,actualBarrier,issue,completion,projection,completionHere,own⟩ :=
        transfer_object_completion_in_graph p profile initial e w thread first second _
          aTransfer secondInThread
      have lists := List.append_cancel_left (projection.symm.trans aEvents)
      have events := (List.cons.inj lists).1
      rw [events] at completionHere
      exact copy_object_completion_at_event p profile initial a b pre e w complete thread first.instruction
        mapA barrierA issue completion id completionHere own here
    · obtain ⟨actualMap,actualBarrier,issue,completion,projection,completionHere,own⟩ :=
        transfer_object_completion_in_graph p profile initial e w thread second snapshot.refilled _
          bTransfer refilledInThread
      have lists := List.append_cancel_left (projection.symm.trans bEvents)
      have events := (List.cons.inj lists).1
      rw [events] at completionHere
      exact copy_object_completion_at_event p profile initial a b pre e w complete thread second.instruction
        mapB barrierB issue completion id completionHere own here

#print axioms matrix_refill_object_provenance
end HopperMatmulParam.Witness
