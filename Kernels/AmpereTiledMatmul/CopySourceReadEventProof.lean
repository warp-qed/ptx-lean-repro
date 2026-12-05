import Kernels.AmpereTiledMatmul.CopySourceByteValueProof

namespace AmpereTiledMatmul.Verification
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Locate the actual cp.async source read in the same observed graph.
This does not choose a source value or a replacement Oracle. -/
theorem observed_copy_source_read (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (e : ObservedExecution (kernel p profile initial)) (w : ConsistencyWitness)
    (admitted : KernelAdmitted (kernel p profile initial)) (thread : ThreadCoord (geometry p))
    (index : Nat) (state : MachineState) (before : index≤e.execution.steps thread)
    (reached : runState p profile thread (e.execution.oracle thread) index=state)
    (instruction : Nat) (read write : MemoryAccess SymbolicByte)
    (members : ∀ event∈cpAsyncEvents ((geometry p).threadId thread) instruction (some read) write,event∈state.events) :
    ∃ id,
      (w.graph e).event? id=some
        ⟨.asynchronous ((geometry p).threadId thread) instruction 0 0,
         .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some read,none⟩⟩ ∧
      (w.graph e).memory? id=some
        ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some read,none⟩ := by
  have member:=members
    (⟨.asynchronous ((geometry p).threadId thread) instruction 0 0,
      .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some read,none⟩⟩ : Event SymbolicByte)
    (by simp [cpAsyncEvents])
  obtain ⟨id,found⟩:=observed_event_of_prefix e admitted thread index before state reached _ member
  have actual : (w.graph e).event? id=some
      ⟨.asynchronous ((geometry p).threadId thread) instruction 0 0,
        .memory ⟨.gpuThread ((geometry p).threadId thread),.load,⟨.weak,none,.generic⟩,some read,none⟩⟩:=
    found w.rf w.co w.sc
  refine ⟨id,actual,?_⟩
  simp [ExecutionGraph.memory?,actual,Event.memory?]

#print axioms observed_copy_source_read
end AmpereTiledMatmul.Verification
