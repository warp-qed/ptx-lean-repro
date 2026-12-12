import Kernels.AmpereTiledMatmul.NativeCompletedRunFrameProof

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model

/-- Same actual Oracle and finite per-thread step counts, in the original
launch. Completion is proved below from the actual enlarged protocols. -/
def originalCandidate {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {larger : MemoryEnvironment} (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    ExecutionCandidate (kernel p profile initial) := ⟨candidate.oracle,candidate.steps⟩

theorem finalState_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) (thread : ThreadCoord (geometry p)) :
    (originalCandidate e.execution).finalState thread=e.execution.finalState thread :=
  completed_consistent_run_eq p profile initial a b pre larger extension e complete w constraints
    thread (e.execution.steps thread)

/-- Original completion at the SAME actual step counts. This does not assert
that the enlarged graph's Observer domain or all22 constraints have already
been transported to a different graph. -/
theorem original_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    (originalCandidate e.execution).Complete := by
  intro thread
  rw [finalState_eq p profile initial a b pre larger extension e complete w constraints thread]
  exact complete thread

theorem program_events_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    (originalCandidate e.execution).events=e.execution.events := by
  change (geometry p).threadCoords.flatMap (fun thread=>((originalCandidate e.execution).finalState thread).events)=
    (geometry p).threadCoords.flatMap (fun thread=>(e.execution.finalState thread).events)
  congr 1
  funext thread
  exact congrArg MachineState.events (finalState_eq p profile initial a b pre larger extension e complete w constraints thread)

#print axioms finalState_eq
#print axioms original_complete
#print axioms program_events_eq
end AmpereTiledMatmul.NativeFrame
