import Kernels.HopperMatmulParam.ProgramMBarrierShapeOutputProof
import Common.Proof.Execution.Collectives.WgmmaObservedEventRules

namespace HopperMatmulParam
open PTX.Model
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Every actual program-origin mbarrier record on the observed graph is one
of this kernel's explicit init/arrive/wait forms.  Asynchronous completion
events are deliberately outside this statement, and phase identity is not
assumed from parity. -/
theorem graph_program_mbarrier_shape (p : Params) (profile : MachineProfile)
    (initial : InitialMemory)
    (matrixA : Matrix 64 (inner p)) (matrixB : Matrix (inner p) 8) (pre : Pre p initial matrixA matrixB) (e : ObservedExecution (kernel p profile initial))
    (w : ConsistencyWitness) (complete : e.execution.Complete)
    (id : Nat) (point : ProgramPoint) (record : MBarrierRecord)
    (found : (w.graph e).event? id=some ⟨.program point,.mbarrier record⟩) :
    ∃ thread : ThreadCoord (geometry p),ProgramBarrierShape p thread point record := by
  let event : Event SymbolicByte:=⟨.program point,.mbarrier record⟩
  have observed : event∈e.events := List.mem_iff_getElem?.mpr ⟨id,found⟩
  have raw:=observed_program_event_in_execution e event point observed rfl
  obtain ⟨thread,member⟩:=(e.execution.event_mem event).mp raw
  have property:=complete_thread_barrier_shape p profile initial matrixA matrixB pre thread (e.execution.oracle thread)
    (e.execution.steps thread) (complete thread)
  change event∈(runState p profile initial thread (e.execution.oracle thread) (e.execution.steps thread)).events at member
  exact ⟨thread,property event member point record rfl⟩

#print axioms graph_program_mbarrier_shape
end HopperMatmulParam
