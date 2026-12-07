import Kernels.HopperMatmulParam.WitnessBulkCompletionPresentProof
namespace HopperMatmulParam.Witness
open PTX.Model
set_option maxHeartbeats 8000000
set_option maxRecDepth 32768

/-- Project the real complete-tx and its owning issue from ONE actual TMA
transfer, without assuming the global bulk protocol or memory laws. -/
theorem transfer_object_completion_in_graph
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (transfer : TmaTransfer p initial thread (e.execution.oracle thread) spec state next)
    (inThread : next.events ⊆ e.execution.threadEvents thread) :
    ∃ (map : TensorMap2D) (barrier : ByteAddress) (issue complete : Nat),
      objectEvents next.events = objectEvents state.events ++
        [copyObjectEvent p thread state.instruction map barrier] ∧
      (w.graph e).event? complete = some (copyObjectEvent p thread state.instruction map barrier) ∧
      (w.graph e).bulkCompleteTxOf issue complete := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,firstDataQuery,
    ⟨descriptorAddress,pointer,mapRead⟩,xRead,yRead,destinationRead,barrierRead,descriptorRead,
    data,events,queries⟩ := transfer.data
  obtain ⟨actualBarrier,issue,complete,address,issueHere,completeHere,own⟩ :=
    transfer.own_completion_in_same_graph e w thread state next spec map
      ⟨descriptorAddress,firstDataQuery,pointer,mapRead⟩ inThread
  have barrierEq := Except.ok.inj (address.symm.trans barrierRead)
  subst actualBarrier
  refine ⟨map,barrier,issue,complete,?_,completeHere,own⟩
  obtain ⟨raw,access,descriptorPointer,read,descriptorEq⟩ :=
    MachineState.tensorMapRead_event_provenance state (geometry p) thread (memory p initial)
      spec map descriptor descriptorRead
  have empty := object_events_empty_memory effects
    (MachineState.tma2DElements_effect_memory state (geometry p) thread (memory p initial)
      (e.execution.oracle thread) spec map x.toInt y.toInt destination query effects data)
  rw [events,object_events_append]
  simp only [tma2DEvents,object_events_append,empty]
  simp [objectEvents,objectEvent?,descriptorEq,copyObjectEvent]

#print axioms transfer_object_completion_in_graph
end HopperMatmulParam.Witness
