import Kernels.AmpereTiledMatmul.ComponentBInputValueProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

theorem observed_matrix_control (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (thread : ThreadCoord (geometry p))
    (index : Nat) (s next : MachineState) (spec : LdMatrixInstruction)
    (d : MachineState.LdMatrixData spec)
    (before : index≤e.execution.steps thread)
    (reached : runState p profile thread (e.execution.oracle thread) index=next)
    (valid : d.Valid s next (geometry p) thread (memory p) (e.execution.oracle thread)) :
    ∃ id,(w.graph e).ldMatrix? id=some
      (⟨(geometry p).threadId thread,s.instruction,0,0⟩,d.record s) := by
  have member : d.controlEvent s (geometry p) thread∈next.events:=by
    rw [valid.nextState]
    exact d.control_mem s (geometry p) thread
  obtain ⟨id,actual⟩:=observed_event_of_prefix e admitted thread index before next reached _ member
  have eventHere : (w.graph e).event? id=some (d.controlEvent s (geometry p) thread):=actual w.rf w.co w.sc
  exact ⟨id,by simp [ExecutionGraph.ldMatrix?,eventHere,MachineState.LdMatrixData.controlEvent]⟩

#print axioms observed_matrix_control
end AmpereTiledMatmul.Verification
