import Kernels.ScalarMatmul.NativeRunFrameProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section

def extendedKernel (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (larger : MemoryEnvironment) : KernelLaunch :=
  {kernel p profile initial with memory:=larger}

def originalCandidate {p : Params} {profile : MachineProfile} {initial : InitialMemory}
    {larger : MemoryEnvironment} (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    ExecutionCandidate (kernel p profile initial) := ⟨candidate.oracle,candidate.steps⟩

theorem finalState_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) (thread : ThreadCoord (geometry p)) :
    (originalCandidate candidate).finalState thread=candidate.finalState thread :=
  run_eq p initial a b pre thread profile (candidate.oracle thread) larger extension (candidate.steps thread)

theorem complete_iff (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    (originalCandidate candidate).Complete ↔ candidate.Complete := by
  constructor
  · intro complete thread
    rw [← finalState_eq p profile initial a b pre larger extension candidate thread]
    exact complete thread
  · intro complete thread
    rw [finalState_eq p profile initial a b pre larger extension candidate thread]
    exact complete thread

theorem program_events_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (candidate : ExecutionCandidate (extendedKernel p profile initial larger)) :
    (originalCandidate candidate).events=candidate.events := by
  change (geometry p).threadCoords.flatMap (fun thread => ((originalCandidate candidate).finalState thread).events)=
    (geometry p).threadCoords.flatMap (fun thread => (candidate.finalState thread).events)
  congr 1
  funext thread
  exact congrArg MachineState.events (finalState_eq p profile initial a b pre larger extension candidate thread)

/-- Recover the full original source normal form for ANY complete enlarged
candidate, using proved run equality rather than a predicted read answer. -/
theorem complete_data (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (thread : ThreadCoord (geometry p)) :
    ∃ d : ThreadData,d.Valid p thread (e.execution.oracle thread) ∧
      d.LaunchArguments p ∧ e.execution.finalState thread=d.finalState p thread := by
  obtain ⟨d,arguments,valid,_,final⟩ := complete_run_normal_form p profile thread
    (e.execution.oracle thread) (e.execution.steps thread)
    ((complete_iff p profile initial a b pre larger extension e.execution).mpr complete thread)
  exact ⟨d,valid,arguments,(finalState_eq p profile initial a b pre larger extension e.execution thread).symm.trans final⟩

#print axioms finalState_eq
#print axioms complete_iff
#print axioms program_events_eq
#print axioms complete_data
end
end ScalarMatmul.NativeFrame
