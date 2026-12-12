import Kernels.MoERouting.NativeAllocationFrameProof

namespace MoERouting.NativeAllocation
open PTX.Model
noncomputable section

/-- Independent construction of native zero inputs and original Pre through
any checked compatible extension. No correctness/nonvacuity theorem is used. -/
theorem extended_zero_pre_instance (p : Params) (valid : p.arena.Valid) (other : InitialMemory)
    (geometryValid : (geometry p).structuralValidity)
    (coverage : p.n.toNat≤p.grid*p.block) (indexNoWrap : p.grid*p.block≤2^32)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old ∈ p.arena.nativeLaunchRegions p.launch 32,∀ new ∈ extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
        (p.arena.nativeLaunchRegions p.launch 32++extra)=.ok larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p other)
        [NativeMemory.inputBuffer p .score0 (fun _=>0),NativeMemory.inputBuffer p .score1 (fun _=>0)]=
          .ok (NativeMemory.initial p (fun _=>0) (fun _=>0) other) ∧
      Pre p (NativeMemory.initial p (fun _=>0) (fun _=>0) other) (fun _=>0) (fun _=>0) := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ):=by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  obtain ⟨larger,checked,extension,initialized,pre⟩:=extra_allocations_preserve_native_inputs p valid
    (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0) other (fun _=>zero) (fun _=>zero)
    geometryValid coverage indexNoWrap extra validExtra fitsExtra compatible
  exact ⟨larger,checked,initialized,by simpa using pre⟩

#print axioms extended_zero_pre_instance
end
end MoERouting.NativeAllocation
