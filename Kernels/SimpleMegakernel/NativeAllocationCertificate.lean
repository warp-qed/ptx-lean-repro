import Kernels.SimpleMegakernel.NativeAllocationProof
import Kernels.SimpleMegakernel.NativeNonvacuityFrameProof
import Frontend.NativeInputFrameRules
import Frontend.NativeObservationDomain
namespace SimpleMegakernel.Unified.NativeAllocation
open PTX.Model

/-- Entire real native input initialization and original Pre from a checked
finite compatible extension. No final correctness or existence theorem is used. -/
theorem extra_allocations_preserve_native_inputs (p : Params) (other : InitialMemory)
    (noWrap : ∀ cell,p.base cell+4≤2^64)
    (aligned : ∀ cell,p.base cell%4=0)
    (disjoint : ∀ first last,first≠last → p.base first+4≤p.base last ∨ p.base last+4≤p.base first)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region∈extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old∈regions p,∀ new∈extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing
        (memory p).entryParameters (regions p++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory p) larger ∧
      Source.initializeNativeGlobalInputs larger 0 (NativeMemory.parameterBase p other)
        [NativeMemory.counterBuffer p]=.ok (NativeMemory.initial p other) ∧
      Pre p (NativeMemory.initial p other) := by
  obtain ⟨larger,checked,extension,initialized⟩ := Source.checkedNativeAllocationMemory_append_initialized
    (memory p).addressing (memory p).entryParameters (regions p) extra (memory p)
    (checked_memory_matches p noWrap disjoint) validExtra fitsExtra compatible
    0 (NativeMemory.parameterBase p other) (NativeMemory.initial p other) [NativeMemory.counterBuffer p]
    (NativeMemory.native_inputs_initialized p other noWrap aligned disjoint)
  exact ⟨larger,checked,extension,initialized,
    NativeMemory.original_pre_from_native_inputs p other noWrap aligned disjoint⟩

theorem checked_extension_certificates (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (pre : Pre p initial) (addressing : AddressModel) (parameters : EntryParameterImage)
    (regions : List Source.NativeAllocation) (larger : MemoryEnvironment)
    (checked : Source.checkedNativeAllocationMemory addressing parameters regions=.ok larger)
    (extension : Source.NativeMemoryExtends (memory p) larger) :
    (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e → e.execution.Complete → Post e.observe) ∧
    (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e ∧ e.execution.Complete) :=
  NativeFrame.correctness_and_nonvacuity p profile initial pre larger
    (Source.checkedNativeGlobalObservationDomain addressing parameters regions larger checked) extension

/-- Arbitrary actual host/device inputs,original metadata and valid compatible
extra views yield the real expanded unified-model certificate. The SAME witness
contains the two counter RMWs and all added Observer reads. -/
theorem extra_allocations_certified_native_inputs (p : Params) (profile : MachineProfile) (other : InitialMemory)
    (noWrap : ∀ cell,p.base cell+4≤2^64)
    (aligned : ∀ cell,p.base cell%4=0)
    (disjoint : ∀ first last,first≠last → p.base first+4≤p.base last ∨ p.base last+4≤p.base first)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region∈extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old∈regions p,∀ new∈extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing
        (memory p).entryParameters (regions p++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory p) larger ∧
      Source.initializeNativeGlobalInputs larger 0 (NativeMemory.parameterBase p other)
        [NativeMemory.counterBuffer p]=.ok (NativeMemory.initial p other) ∧
      Pre p (NativeMemory.initial p other) ∧
      (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p other) larger),
        Consistent e → e.execution.Complete → Post e.observe) ∧
      (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p other) larger),
        Consistent e ∧ e.execution.Complete) := by
  obtain ⟨larger,checked,extension,initialized,pre⟩ :=
    extra_allocations_preserve_native_inputs p other noWrap aligned disjoint extra validExtra fitsExtra compatible
  obtain ⟨correct,nonvacuous⟩ := checked_extension_certificates p profile (NativeMemory.initial p other)
    pre (memory p).addressing (memory p).entryParameters (regions p++extra) larger checked extension
  exact ⟨larger,checked,extension,initialized,pre,correct,nonvacuous⟩

#print axioms extra_allocations_preserve_native_inputs
#print axioms checked_extension_certificates
#print axioms extra_allocations_certified_native_inputs
end SimpleMegakernel.Unified.NativeAllocation
