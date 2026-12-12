import Kernels.ScalarMatmul.NativeAllocationFrameProof
import Kernels.ScalarMatmul.NativeNonvacuityFrameProof
import Frontend.NativeObservationDomain

namespace ScalarMatmul.NativeAllocation
open PTX.Model
noncomputable section

/-- The entire actual finite global Observer domain is constructed from the
checked table; correctness and a SAME22 complete witness share that model. -/
theorem checked_extension_certificates (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (a : Matrix p.m.toNat p.k.toNat) (b : Matrix p.k.toNat p.n.toNat) (pre : Pre p initial a b)
    (addressing : AddressModel) (parameters : EntryParameterImage)
    (regions : List Source.NativeAllocation) (larger : MemoryEnvironment)
    (checked : Source.checkedNativeAllocationMemory addressing parameters regions=.ok larger)
    (extension : Source.NativeMemoryExtends (memory p) larger) :
    (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e → e.execution.Complete → Post p a b e.observe) ∧
    (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e ∧ e.execution.Complete) :=
  NativeFrame.correctness_and_nonvacuity p profile initial a b pre larger extension
    (Source.checkedNativeGlobalObservationDomain addressing parameters regions larger checked)

/-- Native-byte initialization, original matrix Pre, universal original Post
and joint nonvacuity under every checked compatible allocation extension.
Original empty-size and K=0 behavior are retained. -/
theorem extra_allocations_certified_native_inputs (p : Params)
    (conditions : NativeMemory.LayoutConditions p)
    (wordsA : Fin (p.elements .a) → BitVec 32) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 32) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsA i)=some (a i))
    (decodedB : ∀ i,NativeFloatInput.decodeFinite .f32 (wordsB i)=some (b i))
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
        (NativeMatrix.realMatrix p.m.toNat p.k.toNat a)
        (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) ∧
      (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p a b other) larger),
        Consistent e → e.execution.Complete → Post p
          (NativeMatrix.realMatrix p.m.toNat p.k.toNat a)
          (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) e.observe) ∧
      (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p a b other) larger),
        Consistent e ∧ e.execution.Complete) := by
  obtain ⟨larger,checked,extension,initialized,pre⟩ :=
    extra_allocations_preserve_native_inputs p conditions wordsA a wordsB b other decodedA decodedB
      extra validExtra fitsExtra compatible
  obtain ⟨correct,nonvacuous⟩ := checked_extension_certificates p profile (NativeMemory.initial p a b other)
    (NativeMatrix.realMatrix p.m.toNat p.k.toNat a) (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) pre
    (memory p).addressing (memory p).entryParameters (regions p++extra) larger checked extension
  exact ⟨larger,checked,extension,initialized,pre,correct,nonvacuous⟩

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
        (NativeMatrix.realMatrix p.m.toNat p.k.toNat (fun _=>0))
        (NativeMatrix.realMatrix p.k.toNat p.n.toNat (fun _=>0)) := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  obtain ⟨larger,checked,extension,initialized,pre⟩ :=
    extra_allocations_preserve_native_inputs p conditions (fun _=>0) (fun _=>0) (fun _=>0) (fun _=>0)
      other (fun _=>zero) (fun _=>zero) extra validExtra fitsExtra compatible
  exact ⟨larger,checked,initialized,pre⟩

#print axioms checked_extension_certificates
#print axioms extra_allocations_certified_native_inputs
#print axioms extended_zero_pre_instance
end
end ScalarMatmul.NativeAllocation
