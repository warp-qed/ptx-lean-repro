import Frontend.NativeInputFrameRules
import Kernels.AmpereTiledMatmul.NativeAllocationProof

namespace AmpereTiledMatmul.NativeAllocation
open PTX.Model
noncomputable section

/-- Checked compatible extensions preserve the actual entire input image and
original matrix Pre. Empty M/N/K and coincident empty views remain admitted.
This theorem does not assume or conclude consistency of an execution. -/
theorem extra_allocations_preserve_native_inputs (p : Params)
    (conditions : NativeMemory.LayoutConditions p)
    (wordsA : Fin (p.elements .a) → BitVec 16) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 16) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f16 (wordsB i)=some (b i))
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old ∈ regions p,∀ new ∈ extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
        (regions p++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory p) larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p other)
        [NativeMemory.inputBuffer p .a wordsA,NativeMemory.inputBuffer p .b wordsB]=
          .ok (NativeMemory.initial p a b other) ∧
      Pre p (NativeMemory.initial p a b other)
        (NativeMatrix.realMatrix false p.m.toNat p.k.toNat a)
        (NativeMatrix.realMatrix true p.k.toNat p.n.toNat b) := by
  obtain ⟨larger,constructed,extension,initialized⟩ :=
    Source.checkedNativeAllocationMemory_append_initialized
      (memory p).addressing (memory p).entryParameters (regions p) extra (memory p)
      (checked_memory_matches p conditions) validExtra fitsExtra compatible p.launch.device
      (NativeMemory.parameterBase p other) (NativeMemory.initial p a b other)
      [NativeMemory.inputBuffer p .a wordsA,NativeMemory.inputBuffer p .b wordsB]
      (NativeMemory.native_inputs_initialized p conditions wordsA a wordsB b other decodedA decodedB)
  exact ⟨larger,constructed,extension,initialized,
    NativeMemory.original_pre_from_native_inputs p conditions wordsA a wordsB b other decodedA decodedB⟩

#print axioms extra_allocations_preserve_native_inputs
end
end AmpereTiledMatmul.NativeAllocation
