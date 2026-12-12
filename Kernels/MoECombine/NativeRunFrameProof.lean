import Kernels.MoECombine.NativePrefixTickFrameProof

namespace MoECombine.NativeFrame
open PTX.Model
noncomputable section

/-- The entire actual state (including events, backing, query cursor and
fault status) agrees for every Oracle and finite run length. -/
theorem run_eq (p : Params) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ)
    (pre : Pre p initial first second) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle) (steps : Nat) :
    MachineState.run program (geometry p) thread profile (memory p) oracle steps=
      MachineState.run program (geometry p) thread profile larger oracle steps:=by
  have loop (n : Nat) :
      Prefix p (buffer_no_wrap p initial first second pre) pre.rowNoWrap pre.columnNoWrap thread
        (runState p profile thread oracle n) ∧
      runState p profile thread oracle n=MachineState.run program (geometry p) thread profile larger oracle n:=by
    induction n with
    | zero=>exact ⟨Prefix.parameters 0 (by omega),rfl⟩
    | succ n ih=>
      have next:=prefix_tick p initial first second pre larger extension thread profile oracle _ ih.1
      exact ⟨next.1,next.2.trans (congrArg (MachineState.tick program (geometry p) thread profile larger oracle) ih.2)⟩
  exact (loop steps).2

#print axioms run_eq
end
end MoECombine.NativeFrame
