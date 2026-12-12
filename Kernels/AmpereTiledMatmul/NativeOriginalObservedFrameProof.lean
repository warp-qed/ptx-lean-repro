import Kernels.AmpereTiledMatmul.NativeGraphPhysicalFrameProof
import Frontend.NativeObservationDomain

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

/-- A proof-side original-layout observed execution, with the SAME actual
Oracle, step counts and observed byte function. Its finite complete domain
is constructed from the checked ORIGINAL allocation table. No original
Consistent premise or conclusion is introduced by this definition. -/
noncomputable def originalObserved (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (e : ObservedExecution (extendedKernel p profile initial larger)) :
    ObservedExecution (kernel p profile initial) :=
  ⟨originalCandidate e.execution,
    Source.checkedNativeGlobalObservationDomain (memory p).addressing (memory p).entryParameters
      (NativeAllocation.regions p) (memory p)
      (NativeAllocation.checked_memory_matches p (NativeMemory.LayoutConditions.of_pre pre)),e.observed⟩

theorem originalObserved_complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger)) (complete : e.execution.Complete)
    (w : ConsistencyWitness) (constraints : CandidateConstraints e w) :
    (originalObserved p profile initial a b pre larger e).execution.Complete :=
  original_complete p profile initial a b pre larger extension e complete w constraints

/-- Both full domains observe every old global physical byte. The original
representative may differ from the enlarged domain's representative; actual
coverage and physical identity suffice for equality of these byte functions.
This theorem does NOT project the enlarged graph's consistency constraints. -/
theorem original_observe_eq_at_global (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (e : ObservedExecution (extendedKernel p profile initial larger))
    (device : Nat) (offset : BitVec 64) (physical : PhysicalByte)
    (mapped : (memory p).layout ⟨.global device,offset⟩=some physical) :
    (originalObserved p profile initial a b pre larger e).observe physical=e.observe physical := by
  rw [(originalObserved p profile initial a b pre larger e).observe_allocated device offset physical mapped,
    e.observe_allocated device offset physical (extension.layout _ _ mapped)]
  rfl

#print axioms originalObserved_complete
#print axioms original_observe_eq_at_global
end AmpereTiledMatmul.NativeFrame
