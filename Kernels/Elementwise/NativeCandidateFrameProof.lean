import Kernels.Elementwise.NativeRunFrameProof

namespace Elementwise.NativeFrame
open PTX.Model
noncomputable section

def extendedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) : KernelLaunch :=
  {kernel p profile initial with memory:=larger}

def originalCandidate {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {larger : MemoryEnvironment} (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    ExecutionCandidate (kernel p profile initial) := ⟨candidate.oracle,candidate.steps⟩

theorem finalState_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) (thread : ThreadCoord (geometry p)) :
    (originalCandidate candidate).finalState thread=candidate.finalState thread :=
  run_eq p initial xs alpha beta pre larger extension thread profile (candidate.oracle thread) (candidate.steps thread)

theorem complete_iff (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    (originalCandidate candidate).Complete ↔ candidate.Complete := by
  constructor
  · intro complete thread
    rw [← finalState_eq p profile initial xs alpha beta pre larger extension candidate thread]
    exact complete thread
  · intro complete thread
    rw [finalState_eq p profile initial xs alpha beta pre larger extension candidate thread]
    exact complete thread

theorem program_events_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    (originalCandidate candidate).events=candidate.events := by
  change (geometry p).threadCoords.flatMap (fun thread => ((originalCandidate candidate).finalState thread).events)=
    (geometry p).threadCoords.flatMap (fun thread => (candidate.finalState thread).events)
  congr 1
  funext thread
  exact congrArg MachineState.events (finalState_eq p profile initial xs alpha beta pre larger extension candidate thread)

/-- Recover the full original source normal form for ANY complete enlarged
candidate, using proved run equality rather than a predicted read answer. -/
theorem complete_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) :
    ∃ d : ThreadData,d.valid (initial:=initial) p thread ∧
      d.launchAndQueries (initial:=initial) p (e.execution.oracle thread) ∧
      e.execution.finalState thread=d.final p thread := by
  obtain ⟨d,valid,answers,final⟩ := complete_thread_data (initial:=initial) p profile thread
    (e.execution.oracle thread) (e.execution.steps thread)
    ((complete_iff p profile initial xs alpha beta pre larger extension e.execution).mpr complete thread)
  exact ⟨d,valid,answers,(finalState_eq p profile initial xs alpha beta pre larger extension e.execution thread).symm.trans final⟩

#print axioms finalState_eq
#print axioms complete_iff
#print axioms program_events_eq
#print axioms complete_data
end
end Elementwise.NativeFrame
