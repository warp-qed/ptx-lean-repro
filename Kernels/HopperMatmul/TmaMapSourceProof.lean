import Kernels.HopperMatmul.TensorMapValueProof
namespace HopperMatmul
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

theorem TmaTransfer.events_subset {p : Params} {thread : ThreadCoord (geometry p)}
    {O : Oracle} {spec : Tma2DInstruction} {state next : MachineState}
    (transfer : TmaTransfer p thread O spec state next) :
    state.events⊆next.events := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,_,_,_,_,_,_,_,events,_⟩:=transfer.data
  rw [events]
  exact List.subset_append_left _ _

/-- The actual transfer's descriptor is looked up in the same complete
candidate. Only its source pointer is supplied by source-register provenance. -/
theorem TmaTransfer.map_read_of_enabled_laws
    (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix 64 (inner p)) (b : Matrix (inner p) 8) (pre : Pre p initial a b)
    (e : ObservedExecution (kernel p profile initial))
    (admission : KernelAdmitted (kernel p profile initial)) (complete : e.execution.Complete)
    (w : ConsistencyWitness)
    (laws : (w.graph e).toByteGraph.EnabledMemoryLaws (w.graph e).po (w.cause e))
    (thread : ThreadCoord (geometry p)) (state next : MachineState) (spec : Tma2DInstruction)
    (transfer : TmaTransfer p thread (e.execution.oracle thread) spec state next)
    (role : Fin 2)
    (pointer : state.memoryPointer (geometry p) thread spec.tensorMap=
      .ok (p.pointer (tensorMapBuffer role)))
    (inThread : next.events⊆e.execution.threadEvents thread) :
    MachineState.readTensorMap2D (e.execution.oracle thread) state.query=.ok (originalTensorMap p role) := by
  obtain ⟨map,x,y,destination,barrier,descriptor,effects,query,mapRead,xRead,yRead,
    destinationRead,barrierRead,descriptorRead,elements,events,nextQuery⟩:=transfer.data
  have descriptorMember : descriptor∈next.events:=by rw [events];simp [tma2DEvents]
  have rawMember : descriptor∈e.execution.events:=
    (e.execution.event_mem descriptor).mpr ⟨thread,inThread descriptorMember⟩
  have globalMember : descriptor∈e.events:=by
    simp only [ObservedExecution.events]
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ rawMember))
  obtain ⟨id,found⟩:=List.mem_iff_getElem?.mp globalMember
  have mapEq:=tensor_map_of_actual_read_of_enabled_laws p profile initial a b pre e admission complete w laws
    thread state spec map descriptor descriptorRead role pointer id found
  simpa only [mapEq] using mapRead

theorem initial_tma_map_pointer (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (stage role : Fin 2)
    (register : state.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role)))) :
    state.memoryPointer (geometry p) thread (initialTmaSpec stage role).tensorMap=
      .ok (p.pointer (tensorMapBuffer role)) := by
  simp [initialTmaSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
    register,bind,pure,Except.bind,Except.pure]

theorem refill_tma_map_pointer (p : Params) (thread : ThreadCoord (geometry p))
    (state : MachineState) (role : Fin 2)
    (register : state.registers (20+role.val)=some (.bits 64 (p.pointer (tensorMapBuffer role)))) :
    state.memoryPointer (geometry p) thread (refillTmaSpec role).tensorMap=
      .ok (p.pointer (tensorMapBuffer role)) := by
  simp [refillTmaSpec,MachineState.memoryPointer,MachineState.operand,MachineState.pointerBits,
    register,bind,pure,Except.bind,Except.pure]

#print axioms TmaTransfer.events_subset
#print axioms TmaTransfer.map_read_of_enabled_laws
#print axioms initial_tma_map_pointer
#print axioms refill_tma_map_pointer
end HopperMatmul
