import Frontend.NativeInputFrameRules
import Kernels.Elementwise.NativeAllocationProof

namespace Elementwise.NativeAllocation
open PTX.Model
noncomputable section

/-- Arbitrary valid compatible extra allocations preserve actual native input
initialization and the ORIGINAL Pre, including N=0. This lemma does not yet
assert correctness or existence of executions under the larger layout. -/
theorem extra_allocations_preserve_native_inputs (p : Params)
    (words : Fin p.n.toNat → BitVec 32) (values : Fin p.n.toNat → ℚ)
    (alpha beta : ℚ) (other : InitialMemory)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f32 (words i)=some (values i))
    (valid : (geometry p).structuralValidity)
    (coverage : p.n.toNat ≤ p.grid*p.block) (indexNoWrap : p.grid*p.block ≤ 2^32)
    (aligned : ∀ buffer,(p.pointer buffer).toNat%4=0)
    (noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (disjoint : p.x.toNat+4*p.n.toNat ≤ p.y.toNat ∨ p.y.toNat+4*p.n.toNat ≤ p.x.toNat)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths (memory (initial:=NativeMemory.initial p values alpha beta other) p).addressing.widths)
    (compatible : ∀ old ∈ regions p,∀ new ∈ extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory
        (memory (initial:=NativeMemory.initial p values alpha beta other) p).addressing
        (memory (initial:=NativeMemory.initial p values alpha beta other) p).entryParameters
        (regions p++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory (initial:=NativeMemory.initial p values alpha beta other) p) larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p alpha beta other)
        [NativeMemory.inputBuffer p words]=.ok (NativeMemory.initial p values alpha beta other) ∧
      Pre p (NativeMemory.initial p values alpha beta other) (fun i => (values i : ℝ)) (alpha : ℝ) (beta : ℝ) := by
  let initial := NativeMemory.initial p values alpha beta other
  obtain ⟨larger,constructed,extension,initialized⟩ :=
    Source.checkedNativeAllocationMemory_append_initialized
      (memory (initial:=initial) p).addressing (memory (initial:=initial) p).entryParameters
      (regions p) extra (memory (initial:=initial) p)
      (checked_memory_matches p initial noWrap disjoint) validExtra fitsExtra compatible
      p.launch.device (NativeMemory.parameterBase p alpha beta other) initial
      [NativeMemory.inputBuffer p words]
      (NativeMemory.native_inputs_initialized p words values alpha beta other decoded (noWrap .x))
  exact ⟨larger,constructed,extension,initialized,
    NativeMemory.original_pre_from_native_inputs p words values alpha beta other decoded
      valid coverage indexNoWrap aligned noWrap disjoint⟩

#print axioms extra_allocations_preserve_native_inputs
end
end Elementwise.NativeAllocation
