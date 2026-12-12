import Kernels.MoECombine.NativeAllocationFrameProof

namespace MoECombine.NativeAllocation
open PTX.Model
noncomputable section

/-- A native zero input and original Pre through any checked compatible
extension. Correctness and nonvacuity are not used to construct this input. -/
theorem extended_zero_pre_instance (p : Params) (valid : p.arena.Valid)
    (device : p.launch.device=p.arena.device) (other : InitialMemory)
    (geometryValid : (geometry p).structuralValidity) (gridZ : p.grid.z=1) (blockZ : p.block.z=1)
    (rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y)
    (columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x)
    (rowNoWrap : p.grid.y*p.block.y≤2^32) (columnNoWrap : p.grid.x*p.block.x≤2^32)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old ∈ p.arena.nativeLaunchRegions p.launch 32,∀ new ∈ extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
        (p.arena.nativeLaunchRegions p.launch 32++extra)=.ok larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p other)
        [NativeMemory.inputBuffer p 0 (fun _=>0),NativeMemory.inputBuffer p 1 (fun _=>0)]=
          .ok (NativeMemory.initial p (fun _=>0) (fun _=>0) other) ∧
      Pre p (NativeMemory.initial p (fun _=>0) (fun _=>0) other) (fun _ _=>0) (fun _ _=>0) := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ):=by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  obtain ⟨larger,checked,extension,initialized,pre⟩:=extra_allocations_preserve_native_inputs p valid device
    (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) other (fun _=>zero) (fun _=>zero)
    geometryValid gridZ blockZ rowsCovered columnsCovered rowNoWrap columnNoWrap extra validExtra fitsExtra compatible
  have image : NativeMemory.realInput p (fun _=>0)=(fun _ _=>0) := by
    funext i j
    change ((0 : ℚ) : ℝ)=0
    simp
  rw [image] at pre
  exact ⟨larger,checked,initialized,pre⟩

#print axioms extended_zero_pre_instance
end
end MoECombine.NativeAllocation
