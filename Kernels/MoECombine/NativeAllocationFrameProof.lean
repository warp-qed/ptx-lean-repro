import Frontend.NativeInputFrameRules
import Kernels.MoECombine.NativeAllocationProof

namespace MoECombine.NativeAllocation
open PTX.Model
noncomputable section

/-- The complete checked arena and parameter table, not only the two
provided inputs, survives an arbitrary compatible allocation extension.
Unprovided bytes keep their original arbitrary initial values. This is
input/Pre preservation; execution consistency is proved separately. -/
theorem extra_allocations_preserve_native_inputs (p : Params) (valid : p.arena.Valid)
    (device : p.launch.device=p.arena.device)
    (firstWords secondWords : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32)
    (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) (other : InitialMemory)
    (firstDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (firstWords j)=some (first j))
    (secondDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (secondWords j)=some (second j))
    (geometryValid : (geometry p).structuralValidity) (gridZ : p.grid.z=1) (blockZ : p.block.z=1)
    (rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y)
    (columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x)
    (rowNoWrap : p.grid.y*p.block.y≤2^32) (columnNoWrap : p.grid.x*p.block.x≤2^32)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old ∈ p.arena.nativeLaunchRegions p.launch 32,∀ new ∈ extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
        (p.arena.nativeLaunchRegions p.launch 32++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory p) larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p other)
        [NativeMemory.inputBuffer p 0 firstWords,NativeMemory.inputBuffer p 1 secondWords]=
          .ok (NativeMemory.initial p first second other) ∧
      Pre p (NativeMemory.initial p first second other)
        (NativeMemory.realInput p first) (NativeMemory.realInput p second) := by
  have checked : Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
      (p.arena.nativeLaunchRegions p.launch 32)=.ok (memory p):=checked_memory_matches p valid
  obtain ⟨larger,constructed,extension,initialized⟩:=
    Source.checkedNativeAllocationMemory_append_initialized
      (memory p).addressing (memory p).entryParameters (p.arena.nativeLaunchRegions p.launch 32) extra (memory p)
      checked validExtra fitsExtra compatible p.launch.device (NativeMemory.parameterBase p other)
      (NativeMemory.initial p first second other)
      [NativeMemory.inputBuffer p 0 firstWords,NativeMemory.inputBuffer p 1 secondWords]
      (NativeMemory.native_inputs_initialized p valid device firstWords secondWords first second other firstDecoded secondDecoded)
  exact ⟨larger,constructed,extension,initialized,
    NativeMemory.original_pre_from_native_inputs p valid device firstWords secondWords first second other
      firstDecoded secondDecoded geometryValid gridZ blockZ rowsCovered columnsCovered rowNoWrap columnNoWrap⟩

#print axioms extra_allocations_preserve_native_inputs
end
end MoECombine.NativeAllocation
