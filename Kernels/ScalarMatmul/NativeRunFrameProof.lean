import Kernels.ScalarMatmul.NativeLoopProgressProof

namespace ScalarMatmul.NativeFrame
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

abbrev ReachablePrefix (p : Params) (thread : ThreadCoord (geometry p)) (oracle : Oracle) (s : MachineState) :=
  EntryPrefix p thread s ∨ LoopPrefix p thread oracle s

theorem prefix_tick (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger)
    (s : MachineState) (known : ReachablePrefix p thread oracle s) :
    ReachablePrefix p thread oracle (MachineState.tick program (geometry p) thread profile (memory p) oracle s) ∧
    MachineState.tick program (geometry p) thread profile (memory p) oracle s=
      MachineState.tick program (geometry p) thread profile larger oracle s := by
  rcases known with entry | loop
  · obtain ⟨next,equal⟩ := entry_prefix_tick p thread profile oracle larger extension s entry
    refine ⟨?_,equal⟩
    rcases next with entry | ⟨rowActive,colActive,next⟩
    · exact Or.inl entry
    · obtain ⟨h,empty,state⟩ := empty_active_history p thread oracle rowActive colActive
      rw [next,←state]
      exact Or.inr (LoopPrefix.loop h)
  · obtain ⟨next,equal⟩ := loop_prefix_tick p initial a b pre thread profile oracle larger extension s loop
    exact ⟨Or.inr next,equal⟩

/-- Complete MachineState equality for every actual Oracle and finite fuel,
including bad answers, faulted/exited prefixes, out-of-range threads and K=0.
Reachability and original address bounds are proved rather than added to Pre. -/
theorem run_eq (p : Params) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (thread : ThreadCoord (geometry p)) (profile : MachineProfile) (oracle : Oracle)
    (larger : MemoryEnvironment) (extension : Source.NativeMemoryExtends (memory p) larger) (steps : Nat) :
    MachineState.run program (geometry p) thread profile (memory p) oracle steps=
      MachineState.run program (geometry p) thread profile larger oracle steps := by
  have all : ∀ steps,ReachablePrefix p thread oracle
      (MachineState.run program (geometry p) thread profile (memory p) oracle steps) ∧
      MachineState.run program (geometry p) thread profile (memory p) oracle steps=
        MachineState.run program (geometry p) thread profile larger oracle steps := by
    intro count
    induction count with
    | zero => exact ⟨Or.inl (EntryPrefix.parameters 0 (by decide)),rfl⟩
    | succ count ih =>
        obtain ⟨next,equal⟩ := prefix_tick p initial a b pre thread profile oracle larger extension _ ih.1
        exact ⟨next,equal.trans (congrArg (MachineState.tick program (geometry p) thread profile larger oracle) ih.2)⟩
  exact (all steps).2

#print axioms prefix_tick
#print axioms run_eq
end
end ScalarMatmul.NativeFrame
