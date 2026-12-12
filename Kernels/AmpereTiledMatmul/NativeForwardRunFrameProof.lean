import Kernels.AmpereTiledMatmul.NativeOpcodeFrameProof
import Common.Proof.Execution.Trace.RunRules

namespace AmpereTiledMatmul.NativeFrame
open PTX.Model

/-- Forward transport of every prefix of an original exited execution,
including exact backing,query cursor and async/control/memory events.
No new termination or universal enlarged-candidate certificate is asserted. -/
theorem run_of_exited (p : Params) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle)
    (steps : Nat)
    (exited : (MachineState.run program (geometry p) thread profile (memory p) oracle steps).status=.exited) :
    ∀ index,index≤steps →
      MachineState.run program (geometry p) thread profile larger oracle index=
        MachineState.run program (geometry p) thread profile (memory p) oracle index := by
  intro index
  induction index with
  | zero => intro bound;rfl
  | succ index ih =>
    intro bound
    have preserved := ih (by omega)
    simp only [MachineState.run]
    rw [preserved]
    have healthy : ∀ fault,
        (MachineState.tick program (geometry p) thread profile (memory p) oracle
          (MachineState.run program (geometry p) thread profile (memory p) oracle index)).status≠.fault fault := by
      intro fault
      exact MachineState.exited_run_no_fault_prefix program (geometry p) thread profile (memory p) oracle
        steps exited (index+1) bound fault
    cases status : (MachineState.run program (geometry p) thread profile (memory p) oracle index).status with
    | exited => simp [MachineState.tick,status]
    | fault fault => simp [MachineState.tick,status]
    | running =>
      cases fetch : program[(MachineState.run program (geometry p) thread profile (memory p) oracle index).pc]? with
      | none =>
        have contradiction := healthy (.invalidPC (MachineState.run program (geometry p) thread profile (memory p) oracle index).pc)
        simp [MachineState.tick,status,fetch] at contradiction
      | some instruction =>
        have member : instruction∈program := List.mem_of_getElem? fetch
        simp only [MachineState.tick,status,fetch]
        apply step_of_nonfaulting p larger extension _ thread profile oracle instruction member
        intro fault
        simpa only [MachineState.tick,status,fetch] using healthy fault

#print axioms run_of_exited
end AmpereTiledMatmul.NativeFrame
