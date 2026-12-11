import Frontend.NativeInputFrameRules
import Kernels.TwoThreadAdd.NativeAllocationProof

namespace TwoThreadAdd.Unified.NativeAllocation
open PTX.Model

/-- Arbitrarily many valid compatible extra views retain actual input bytes,
the entire initialized image and the original Pre. Extra metadata is checked;
this is not yet a transfer of executions under the larger layout. -/
theorem extra_allocations_preserve_native_inputs (p : Params) (a b : Tid → Word)
    (other : InitialMemory)
    (noWrap : ∀ buffer, p.base buffer + 8 ≤ 2^64)
    (aligned : ∀ buffer, p.base buffer % 4 = 0)
    (disjoint : ∀ first last, first ≠ last →
      p.base first + 8 ≤ p.base last ∨ p.base last + 8 ≤ p.base first)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra, region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old ∈ regions p, ∀ new ∈ extra, old.compatible new) :
    ∃ larger, Source.checkedNativeAllocationMemory (memory p).addressing
        (memory p).entryParameters (regions p ++ extra) = .ok larger ∧
      Source.NativeMemoryExtends (memory p) larger ∧
      Source.initializeNativeGlobalInputs larger 0 (NativeMemory.parameterBase p other)
        (NativeMemory.inputBuffers p a b) = .ok (NativeMemory.initial p a b other) ∧
      Pre p (NativeMemory.initial p a b other) a b := by
  have checked : Source.checkedNativeAllocationMemory (memory p).addressing
      (memory p).entryParameters (regions p) = .ok (memory p) :=
    checked_memory_matches p noWrap disjoint
  obtain ⟨larger, constructed, extension, initialized⟩ :=
    Source.checkedNativeAllocationMemory_append_initialized (memory p).addressing
      (memory p).entryParameters (regions p) extra (memory p) checked validExtra fitsExtra compatible
      0 (NativeMemory.parameterBase p other) (NativeMemory.initial p a b other)
      (NativeMemory.inputBuffers p a b) (NativeMemory.native_inputs_initialized p a b other noWrap aligned disjoint)
  exact ⟨larger, constructed, extension, initialized,
    NativeMemory.original_pre_from_native_inputs p a b other noWrap aligned disjoint⟩

#print axioms extra_allocations_preserve_native_inputs
end TwoThreadAdd.Unified.NativeAllocation
