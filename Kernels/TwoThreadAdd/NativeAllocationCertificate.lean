import Kernels.TwoThreadAdd.NativeAllocationFrameProof
import Kernels.TwoThreadAdd.NativeNonvacuityFrameProof
import Frontend.NativeObservationDomain

namespace TwoThreadAdd.Unified.NativeAllocation
open PTX.Model

/-- Actual checked finite native tables supply the complete Observer domain;
there is no assumed-domain premise on this certificate. The original Pre is
unchanged and the same candidate satisfies Consistent and Complete. -/
theorem checked_extension_certificates (p : Params) (profile : MachineProfile)
    (initial : InitialMemory) (a b : Tid → Word) (pre : Pre p initial a b)
    (addressing : AddressModel) (parameters : EntryParameterImage)
    (regions : List Source.NativeAllocation) (larger : MemoryEnvironment)
    (checked : Source.checkedNativeAllocationMemory addressing parameters regions=.ok larger)
    (extension : Source.NativeMemoryExtends (memory p) larger) :
    (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e → e.execution.Complete → Post a b e.observe) ∧
    (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e ∧ e.execution.Complete) :=
  NativeFrame.correctness_and_nonvacuity p profile initial a b pre larger extension
    (Source.checkedNativeGlobalObservationDomain addressing parameters regions larger checked)

/-- From actual host/device input bytes and arbitrary valid compatible extra
views to unchanged initialization, original Pre, universal Post and joint
nonvacuity of the unified 22-constraint model. Extra aliases are retained. -/
theorem extra_allocations_certified_native_inputs (p : Params) (profile : MachineProfile)
    (a b : Tid → Word) (other : InitialMemory)
    (noWrap : ∀ buffer,p.base buffer+8≤2^64)
    (aligned : ∀ buffer,p.base buffer%4=0)
    (disjoint : ∀ first last,first≠last →
      p.base first+8≤p.base last ∨ p.base last+8≤p.base first)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region∈extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old∈regions p,∀ new∈extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing
        (memory p).entryParameters (regions p++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory p) larger ∧
      Source.initializeNativeGlobalInputs larger 0 (NativeMemory.parameterBase p other)
        (NativeMemory.inputBuffers p a b)=.ok (NativeMemory.initial p a b other) ∧
      Pre p (NativeMemory.initial p a b other) a b ∧
      (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p a b other) larger),
        Consistent e → e.execution.Complete → Post a b e.observe) ∧
      (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p a b other) larger),
        Consistent e ∧ e.execution.Complete) := by
  obtain ⟨larger,checked,extension,initialized,pre⟩ :=
    extra_allocations_preserve_native_inputs p a b other noWrap aligned disjoint extra validExtra fitsExtra compatible
  obtain ⟨correct,nonvacuous⟩ := checked_extension_certificates p profile (NativeMemory.initial p a b other)
    a b pre (memory p).addressing (memory p).entryParameters (regions p++extra) larger checked extension
  exact ⟨larger,checked,extension,initialized,pre,correct,nonvacuous⟩

#print axioms checked_extension_certificates
#print axioms extra_allocations_certified_native_inputs
end TwoThreadAdd.Unified.NativeAllocation
