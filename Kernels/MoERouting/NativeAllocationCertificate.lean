import Kernels.MoERouting.NativeAllocationFrameProof
import Kernels.MoERouting.NativeNonvacuityFrameProof
import Kernels.MoERouting.NativeAllocationPreSATProof
import Frontend.NativeObservationDomain

namespace MoERouting.NativeAllocation
open PTX.Model
noncomputable section

/-- Construct the entire global observation domain from the actual checked
finite table, retaining arbitrary compatible views and physical aliases. -/
theorem checked_extension_certificates (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (score0 score1 : Fin p.n.toNat → ℝ) (pre : Pre p initial score0 score1)
    (addressing : AddressModel) (parameters : EntryParameterImage)
    (regions : List Source.NativeAllocation) (larger : MemoryEnvironment)
    (checked : Source.checkedNativeAllocationMemory addressing parameters regions=.ok larger)
    (extension : Source.NativeMemoryExtends (memory p) larger) :
    (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e → e.execution.Complete → Post p score0 score1 e.observe) ∧
    (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),Consistent e ∧ e.execution.Complete) :=
  NativeFrame.correctness_and_nonvacuity p profile initial score0 score1 pre larger extension
    (Source.checkedNativeGlobalObservationDomain addressing parameters regions larger checked)

/-- Actual binary32 input initialization, original Pre, universal routing
Post and per-Pre joint nonvacuity under compatible allocation extensions.
All unprovided bytes in the nine-buffer arena retain their original base. -/
theorem extra_allocations_certified_native_inputs (p : Params) (valid : p.arena.Valid)
    (leftWords rightWords : Fin p.n.toNat → BitVec 32) (left right : Fin p.n.toNat → ℚ)
    (other : InitialMemory)
    (leftDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (leftWords j)=some (left j))
    (rightDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (rightWords j)=some (right j))
    (geometryValid : (geometry p).structuralValidity)
    (coverage : p.n.toNat≤p.grid*p.block) (indexNoWrap : p.grid*p.block≤2^32)
    (extra : List Source.NativeAllocation) (validExtra : Source.nativeAllocationsValid extra)
    (fitsExtra : ∀ region ∈ extra,region.fitsWidths (memory p).addressing.widths)
    (compatible : ∀ old ∈ p.arena.nativeLaunchRegions p.launch 32,∀ new ∈ extra,old.compatible new) (profile : MachineProfile) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
        (p.arena.nativeLaunchRegions p.launch 32++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory p) larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p other)
        [NativeMemory.inputBuffer p .score0 leftWords,NativeMemory.inputBuffer p .score1 rightWords]=
          .ok (NativeMemory.initial p left right other) ∧
      Pre p (NativeMemory.initial p left right other) (fun j=>(left j : ℝ)) (fun j=>(right j : ℝ)) ∧
      (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p left right other) larger),
        Consistent e → e.execution.Complete → Post p (fun j=>(left j : ℝ)) (fun j=>(right j : ℝ)) e.observe) ∧
      (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p left right other) larger),
        Consistent e ∧ e.execution.Complete) := by
  obtain ⟨larger,checked,extension,initialized,pre⟩:=extra_allocations_preserve_native_inputs p valid
    leftWords rightWords left right other leftDecoded rightDecoded geometryValid coverage indexNoWrap extra validExtra fitsExtra compatible
  obtain ⟨correct,nonvacuous⟩:=checked_extension_certificates p profile (NativeMemory.initial p left right other)
    (fun j=>(left j : ℝ)) (fun j=>(right j : ℝ)) pre (memory p).addressing (memory p).entryParameters
    (p.arena.nativeLaunchRegions p.launch 32++extra) larger checked extension
  exact ⟨larger,checked,extension,initialized,pre,correct,nonvacuous⟩

#print axioms checked_extension_certificates
#print axioms extra_allocations_certified_native_inputs
end
end MoERouting.NativeAllocation
