import Kernels.MoERouting.NativePrefixTickFrameProof

namespace MoERouting.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Arbitrary Oracle and every finite step count, including faults and
inactive paths. Neither consistency nor expected input answers are assumed. -/
theorem run_eq (p : Params) (initial : InitialMemory) (score0 score1 : Fin p.n.toNat → ℝ)
    (pre : Pre p initial score0 score1) (larger : MemoryEnvironment)
    (extension : Source.NativeMemoryExtends (memory p) larger)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle) (steps : Nat) :
    MachineState.run program (geometry p) thread profile (memory p) oracle steps=
      MachineState.run program (geometry p) thread profile larger oracle steps:=by
  have loop (n : Nat) : Prefix p pre.noWrap pre.indexNoWrap thread (runState p profile thread oracle n) ∧
      runState p profile thread oracle n=MachineState.run program (geometry p) thread profile larger oracle n:=by
    induction n with
    | zero=>exact ⟨Prefix.parameters 0 (by omega),rfl⟩
    | succ n ih=>
      have next:=prefix_tick p initial score0 score1 pre larger extension thread profile oracle _ ih.1
      refine ⟨next.1,next.2.trans ?_⟩
      exact congrArg (MachineState.tick program (geometry p) thread profile larger oracle) ih.2
  exact (loop steps).2

#print axioms run_eq
end
end MoERouting.NativeFrame
