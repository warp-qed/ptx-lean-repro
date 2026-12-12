import Kernels.AmpereTiledMatmul.NativeCorrectnessFrameProof
import Kernels.AmpereTiledMatmul.WitnessJointCertificateProof

namespace AmpereTiledMatmul.NativeWitness
open PTX.Model NativeFrame
set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

/-- Reuse the positively constructed original execution's actual Oracle and
finite step counts. This definition supplies no new consistency assumption. -/
noncomputable def execution (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) : ExecutionCandidate (extendedKernel p profile initial larger) :=
  let original := Witness.execution p profile initial a b pre
  ⟨original.oracle,original.steps⟩

/-- Positive whole-state preservation up to every actual constructed thread
completion. It uses original successful evaluation, never new Consistent. -/
theorem run_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (thread : ThreadCoord (geometry p)) (index : Nat)
    (bound : index≤(execution p profile initial a b pre larger).steps thread) :
    runNative p profile thread larger ((execution p profile initial a b pre larger).oracle thread) index=
      runState p profile thread ((Witness.execution p profile initial a b pre).oracle thread) index := by
  have completed := Witness.execution_complete p profile initial a b pre thread
  exact run_of_exited p larger extension thread profile
    ((Witness.execution p profile initial a b pre).oracle thread)
    ((Witness.execution p profile initial a b pre).steps thread) completed index bound

theorem finalState_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (thread : ThreadCoord (geometry p)) :
    (execution p profile initial a b pre larger).finalState thread=
      (Witness.execution p profile initial a b pre).finalState thread :=
  run_eq p profile initial a b pre larger extension thread
    ((execution p profile initial a b pre larger).steps thread) (Nat.le_refl _)

theorem complete (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger) :
    (execution p profile initial a b pre larger).Complete := by
  intro thread
  rw [finalState_eq p profile initial a b pre larger extension thread]
  exact Witness.execution_complete p profile initial a b pre thread

theorem faultFree (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger) :
    (execution p profile initial a b pre larger).FaultFree :=
  ExecutionCandidate.complete_faultFree _ (complete p profile initial a b pre larger extension)

theorem program_events_eq (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger) :
    (execution p profile initial a b pre larger).events=(Witness.execution p profile initial a b pre).events := by
  change (geometry p).threadCoords.flatMap (fun thread=>((execution p profile initial a b pre larger).finalState thread).events)=
    (geometry p).threadCoords.flatMap (fun thread=>((Witness.execution p profile initial a b pre).finalState thread).events)
  congr 1
  funext thread
  exact congrArg MachineState.events (finalState_eq p profile initial a b pre larger extension thread)

#print axioms run_eq
#print axioms complete
#print axioms program_events_eq
end AmpereTiledMatmul.NativeWitness
