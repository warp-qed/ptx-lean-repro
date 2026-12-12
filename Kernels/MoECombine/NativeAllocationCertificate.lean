import Kernels.MoECombine.NativeAllocationFrameProof
import Kernels.MoECombine.NativeNonvacuityFrameProof
import Kernels.MoECombine.NativeAllocationPreSATProof
import Frontend.NativeObservationDomain

namespace MoECombine.NativeAllocation
open PTX.Model
noncomputable section

/-- The complete Observer domain is generated from the actual checked
finite allocation table, retaining all compatible views and physical aliases. -/
theorem checked_extension_certificates (p : Params) (profile : MachineProfile) (initial : InitialMemory)
    (first second : Fin p.arena.n.toNat → Fin p.arena.h.toNat → ℝ) (pre : Pre p initial first second)
    (addressing : AddressModel) (parameters : EntryParameterImage)
    (regions : List Source.NativeAllocation) (larger : MemoryEnvironment)
    (checked : Source.checkedNativeAllocationMemory addressing parameters regions=.ok larger)
    (extension : Source.NativeMemoryExtends (memory p) larger) :
    (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),
      Consistent e → e.execution.Complete → Post p first second e.observe) ∧
    (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile initial larger),Consistent e ∧ e.execution.Complete) :=
  NativeFrame.correctness_and_nonvacuity p profile initial first second pre larger extension
    (Source.checkedNativeGlobalObservationDomain addressing parameters regions larger checked)

/-- Actual binary32 inputs, original Pre, universal original addition Post
and per-Pre SAME22 joint nonvacuity under arbitrary compatible extensions.
All unprovided bytes in the nine-buffer arena retain their original base. -/
theorem extra_allocations_certified_native_inputs (p : Params) (valid : p.arena.Valid)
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
    (compatible : ∀ old ∈ p.arena.nativeLaunchRegions p.launch 32,∀ new ∈ extra,old.compatible new)
    (profile : MachineProfile) :
    ∃ larger,Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters
        (p.arena.nativeLaunchRegions p.launch 32++extra)=.ok larger ∧
      Source.NativeMemoryExtends (memory p) larger ∧
      Source.initializeNativeGlobalInputs larger p.launch.device (NativeMemory.parameterBase p other)
        [NativeMemory.inputBuffer p 0 firstWords,NativeMemory.inputBuffer p 1 secondWords]=
          .ok (NativeMemory.initial p first second other) ∧
      Pre p (NativeMemory.initial p first second other)
        (NativeMemory.realInput p first) (NativeMemory.realInput p second) ∧
      (∀ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p first second other) larger),
        Consistent e → e.execution.Complete →
          Post p (NativeMemory.realInput p first) (NativeMemory.realInput p second) e.observe) ∧
      (∃ e : ObservedExecution (NativeFrame.extendedKernel p profile (NativeMemory.initial p first second other) larger),
        Consistent e ∧ e.execution.Complete) := by
  obtain ⟨larger,checked,extension,initialized,pre⟩:=extra_allocations_preserve_native_inputs p valid device
    firstWords secondWords first second other firstDecoded secondDecoded geometryValid gridZ blockZ
    rowsCovered columnsCovered rowNoWrap columnNoWrap extra validExtra fitsExtra compatible
  obtain ⟨correct,nonvacuous⟩:=checked_extension_certificates p profile (NativeMemory.initial p first second other)
    (NativeMemory.realInput p first) (NativeMemory.realInput p second) pre (memory p).addressing (memory p).entryParameters
    (p.arena.nativeLaunchRegions p.launch 32++extra) larger checked extension
  exact ⟨larger,checked,extension,initialized,pre,correct,nonvacuous⟩

#print axioms checked_extension_certificates
#print axioms extra_allocations_certified_native_inputs
end
end MoECombine.NativeAllocation
