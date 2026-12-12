import Kernels.AmpereTiledMatmul.NativeComponentBInputValueFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model Verification
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem observed_matrix_control_from_original_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (thread : ThreadCoord (geometry p))
    (index : Nat) (s next : MachineState) (spec : LdMatrixInstruction)
    (d : MachineState.LdMatrixData spec)
    (before : index≤e.execution.steps thread)
    (reached : runNative p profile thread larger (e.execution.oracle thread) index=next)
    (valid : d.Valid s next (geometry p) thread (memory p) (e.execution.oracle thread)) :
    ∃ id,(w.graph e).ldMatrix? id=some
      (⟨(geometry p).threadId thread,s.instruction,0,0⟩,d.record s) := by
  have member : d.controlEvent s (geometry p) thread∈next.events:=by
    rw [valid.nextState]
    exact d.control_mem s (geometry p) thread
  obtain ⟨id,actual⟩:=observed_event_of_prefix e admitted thread index before next reached _ member
  have eventHere : (w.graph e).event? id=some (d.controlEvent s (geometry p) thread):=actual w.rf w.co w.sc
  exact ⟨id,by simp [ExecutionGraph.ldMatrix?,eventHere,MachineState.LdMatrixData.controlEvent]⟩

/-- Every selected ldmatrix component is a real memory read in the observed
execution. Its transfer size follows the common constructor, not row alignment. -/
theorem observed_matrix_data_read_from_original_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (extendedKernel p profile initial larger)) (thread : ThreadCoord (geometry p))
    (index : Nat) (s next : MachineState) (spec : LdMatrixInstruction)
    (d : MachineState.LdMatrixData spec)
    (before : index≤e.execution.steps thread)
    (reached : runNative p profile thread larger (e.execution.oracle thread) index=next)
    (valid : d.Valid s next (geometry p) thread (memory p) (e.execution.oracle thread))
    (i : Fin (2*spec.count.registers)) :
    ∃ id,
      (w.graph e).event? id=some (d.readEvent s (geometry p) thread i) ∧
      (w.graph e).programPoint id=some
        ⟨(geometry p).threadId thread,s.instruction,i.val+1,(d.order.rank i).val+1⟩ ∧
      (w.graph e).memory? id=some
        ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some (d.accesses i),none⟩ ∧
      (d.accesses i).footprint.size=spec.format.bytes ∧
      (d.accesses i).footprint.space=.shared ((geometry p).threadId thread).cta := by
  have member : d.readEvent s (geometry p) thread i∈next.events:=by
    rw [valid.nextState]
    exact d.read_mem s (geometry p) thread i
  obtain ⟨id,actual⟩:=observed_event_of_prefix e admitted thread index before next reached _ member
  have eventHere : (w.graph e).event? id=some (d.readEvent s (geometry p) thread i):=actual w.rf w.co w.sc
  obtain ⟨baseValue,base,_,_,constructed,shared⟩:=
    MachineState.ldMatrixDataAccess_provenance s (geometry p) thread (memory p)
      (e.execution.oracle thread) spec d.values i (d.accesses i) (valid.accesses i)
  obtain ⟨address,_,_,_,size,_,_⟩:=MachineState.makeMemoryAccess_sound _ _ _ _ _ _ _ constructed
  refine ⟨id,eventHere,?_,?_,size,shared⟩
  · simp [ExecutionGraph.programPoint,eventHere,MachineState.LdMatrixData.readEvent,
      Event.programPoint,EventOrigin.programPoint]
  · simp [ExecutionGraph.memory?,eventHere,MachineState.LdMatrixData.readEvent,Event.memory?]


#print axioms observed_matrix_data_read_from_original_data
#print axioms observed_matrix_control_from_original_data
end AmpereTiledMatmul.NativeFrame
