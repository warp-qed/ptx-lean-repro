import Kernels.Elementwise.NativeAllocationFrameProof
import Kernels.Elementwise.NativeNonvacuityFrameProof
import Frontend.NativeObservationDomain

namespace Elementwise.NativeAllocation
open PTX.Model
noncomputable section

/-- The checked finite table constructs the ENTIRE actual Observer domain.
No assumed-domain, noMixed, untaint or expected-Oracle premise is introduced. -/
theorem checked_extension_certificates (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (xs : Fin p.n.toNat → ℝ) (alpha beta : ℝ) (pre : Pre p initial xs alpha beta)
    (addressing : AddressModel) (parameters : EntryParameterImage)
    (regions : List Source.NativeAllocation) (larger : MemoryEnvironment)
    (checked : Source.checkedNativeAllocationMemory addressing parameters regions=.ok larger)
    (extension : Source.NativeMemoryExtends (memory (initial:=initial) p) larger) :
    (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e → e.execution.Complete → Post p xs alpha beta e.observe) ∧
    (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e ∧ e.execution.Complete) :=
  NativeFrame.correctness_and_nonvacuity p profile initial xs alpha beta pre larger extension
    (Source.checkedNativeGlobalObservationDomain addressing parameters regions larger checked)

/-- Actual normalized input initialization, original Pre, universal correctness
and one SAME22 consistent complete candidate under ANY valid compatible extras.
The original zero-length behavior and arbitrary untouched initial bytes remain. -/
theorem extra_allocations_certified_native_inputs (p : Params) (profile : MachineProfile)
    (words : Fin p.n.toNat → BitVec 32) (values : Fin p.n.toNat → ℚ)
    (alpha beta : ℚ) (other : InitialMemory)
    (decoded : ∀ i,NativeFloatInput.decodeFinite .f32 (words i)=some (values i))
    (valid : (geometry p).structuralValidity)
    (coverage : p.n.toNat ≤ p.grid*p.block) (indexNoWrap : p.grid*p.block ≤ 2^32)
    (aligned : ∀ buffer,(p.pointer buffer).toNat%4=0)
    (noWrap : ∀ buffer,(p.pointer buffer).toNat+4*p.n.toNat ≤ 2^64)
    (disjoint : p.x.toNat+4*p.n.toNat ≤ p.y.toNat ∨ p.y.toNat+4*p.n.toNat ≤ p.x.toNat)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths (memory (initial:=NativeMemory.initial p values alpha beta other) p).addressing.widths)
    (compatible : ∀ old ∈ regions p,∀ new ∈ extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory
        (memory (initial:=NativeMemory.initial p values alpha beta other) p).addressing
        (memory (initial:=NativeMemory.initial p values alpha beta other) p).entryParameters
        (regions p++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory (initial:=NativeMemory.initial p values alpha beta other) p) larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p alpha beta other)
        [NativeMemory.inputBuffer p words]=.ok (NativeMemory.initial p values alpha beta other) ∧
      Pre p (NativeMemory.initial p values alpha beta other) (fun i => (values i : ℝ)) (alpha : ℝ) (beta : ℝ) ∧
      (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p values alpha beta other) larger),
        Consistent e → e.execution.Complete → Post p (fun i => (values i : ℝ)) (alpha : ℝ) (beta : ℝ) e.observe) ∧
      (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p values alpha beta other) larger),
        Consistent e ∧ e.execution.Complete) := by
  obtain ⟨larger,checked,extension,initialized,pre⟩ :=
    extra_allocations_preserve_native_inputs p words values alpha beta other decoded valid coverage indexNoWrap
      aligned noWrap disjoint extra validExtra fitsExtra compatible
  obtain ⟨correct,nonvacuous⟩ := checked_extension_certificates p profile
    (NativeMemory.initial p values alpha beta other) (fun i => (values i : ℝ)) alpha beta pre
    (memory (initial:=NativeMemory.initial p values alpha beta other) p).addressing
    (memory (initial:=NativeMemory.initial p values alpha beta other) p).entryParameters (regions p++extra) larger checked extension
  exact ⟨larger,checked,extension,initialized,pre,correct,nonvacuous⟩

/-- An independent original Pre instance under a checked compatible extension.
Neither universal correctness nor the joint existence theorem is invoked. -/
theorem extended_pre_satisfiable (other : InitialMemory)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths
      (memory (initial:=NativeMemory.initial demoParams (fun _=>0) 0 0 other) demoParams).addressing.widths)
    (compatible : ∀ old ∈ regions demoParams,∀ new ∈ extra,old.compatible new) :
    ∃ larger,Source.checkedNativeAllocationMemory
        (memory (initial:=NativeMemory.initial demoParams (fun _=>0) 0 0 other) demoParams).addressing
        (memory (initial:=NativeMemory.initial demoParams (fun _=>0) 0 0 other) demoParams).entryParameters
        (regions demoParams++extra)=.ok larger ∧
      Source.initializeNativeGlobalInputs larger demoParams.launch.device
        (NativeMemory.parameterBase demoParams 0 0 other) [NativeMemory.inputBuffer demoParams (fun _=>0)]=
          .ok (NativeMemory.initial demoParams (fun _=>0) 0 0 other) ∧
      Pre demoParams (NativeMemory.initial demoParams (fun _=>0) 0 0 other) (fun _=>0) 0 0 := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32)=some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite,NativeFloatInput.encoding,FloatFormat.bytes]
  obtain ⟨old,pre⟩ := Elementwise.pre_satisfiable (fun _=>0) 0 0
  obtain ⟨larger,checked,extension,initialized,actualPre⟩ :=
    extra_allocations_preserve_native_inputs demoParams (fun _=>0) (fun _=>0) 0 0 other
      (fun _=>zero) pre.geometry pre.coverage pre.indexNoWrap pre.aligned pre.noWrap pre.disjoint
      extra validExtra fitsExtra compatible
  exact ⟨larger,checked,initialized,by simpa using actualPre⟩

#print axioms extended_pre_satisfiable

#print axioms checked_extension_certificates
#print axioms extra_allocations_certified_native_inputs
end
end Elementwise.NativeAllocation
