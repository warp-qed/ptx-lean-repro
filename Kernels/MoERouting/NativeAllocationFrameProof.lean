import Frontend.NativeInputFrameRules
import Kernels.MoERouting.NativeAllocationProof

namespace MoERouting.NativeAllocation
open PTX.Model
noncomputable section

/-- All nine original arena views and parameter storage are retained.
Compatible extra views preserve the complete native input initialization
and original Pre, including arbitrary unprovided route/expert/output bytes.
This theorem does not assume or conclude execution consistency. -/
theorem extra_allocations_preserve_native_inputs (p : Params) (valid : p.arena.Valid)
    (leftWords rightWords : Fin p.n.toNat → BitVec 32) (left right : Fin p.n.toNat → ℚ)
    (other : InitialMemory)
    (leftDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (leftWords j)=some (left j))
    (rightDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (rightWords j)=some (right j))
    (geometryValid : (geometry p).structuralValidity)
    (coverage : p.n.toNat≤p.grid*p.block) (indexNoWrap : p.grid*p.block≤2^32)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old ∈ p.arena.nativeLaunchRegions p.launch 32,∀ new ∈ extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
        (p.arena.nativeLaunchRegions p.launch 32++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory p) larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p other)
        [NativeMemory.inputBuffer p .score0 leftWords,NativeMemory.inputBuffer p .score1 rightWords]=
          .ok (NativeMemory.initial p left right other) ∧
      Pre p (NativeMemory.initial p left right other) (fun j=>(left j : ℝ)) (fun j=>(right j : ℝ)) := by
  have checked : Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
      (p.arena.nativeLaunchRegions p.launch 32)=.ok (memory p):=checked_memory_matches p valid
  obtain ⟨larger,constructed,extension,initialized⟩:=
    Source.checkedNativeAllocationMemory_append_initialized
      (memory p).addressing (memory p).entryParameters (p.arena.nativeLaunchRegions p.launch 32) extra (memory p)
      checked validExtra fitsExtra compatible p.launch.device (NativeMemory.parameterBase p other)
      (NativeMemory.initial p left right other)
      [NativeMemory.inputBuffer p .score0 leftWords,NativeMemory.inputBuffer p .score1 rightWords]
      (NativeMemory.native_inputs_initialized p valid leftWords rightWords left right other leftDecoded rightDecoded)
  exact ⟨larger,constructed,extension,initialized,
    NativeMemory.original_pre_from_native_inputs p valid leftWords rightWords left right other leftDecoded rightDecoded
      geometryValid coverage indexNoWrap⟩

#print axioms extra_allocations_preserve_native_inputs
end
end MoERouting.NativeAllocation
