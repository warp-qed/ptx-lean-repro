import Kernels.AmpereTiledMatmul.NativeAllocationFrameProof

namespace AmpereTiledMatmul.NativeAllocation
open PTX.Model
noncomputable section

/-- Independent Pre construction for every original layout, including empty
buffers and K=0. No correctness or nonvacuity theorem is used. -/
theorem extended_zero_pre_instance (p : Params) (conditions : NativeMemory.LayoutConditions p)
    (other : InitialMemory) (extra : List Source.NativeAllocation)
    (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old ∈ regions p,∀ new ∈ extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
        (regions p++extra)=.ok larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p other)
        [NativeMemory.inputBuffer p .a (fun _=>0),NativeMemory.inputBuffer p .b (fun _=>0)]=
          .ok (NativeMemory.initial p (fun _=>0) (fun _=>0) other) ∧
      Pre p (NativeMemory.initial p (fun _=>0) (fun _=>0) other)
        (NativeMatrix.realMatrix false p.m.toNat p.k.toNat (fun _=>0))
        (NativeMatrix.realMatrix true p.k.toNat p.n.toNat (fun _=>0)) := by
  have zero : NativeFloatInput.decodeFinite .f16 (0 : BitVec 16)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  obtain ⟨larger,checked,extension,initialized,pre⟩ :=
    extra_allocations_preserve_native_inputs p conditions (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0)
      other (fun _=>zero) (fun _=>zero) extra validExtra fitsExtra compatible
  exact ⟨larger,checked,initialized,pre⟩

#print axioms extended_zero_pre_instance
end
end AmpereTiledMatmul.NativeAllocation
