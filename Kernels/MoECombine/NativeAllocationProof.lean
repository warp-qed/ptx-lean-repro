import Kernels.MoEPipeline.ArenaNativeAllocationRules
import Kernels.MoECombine.NativeCertificate

namespace MoECombine.NativeAllocation
open PTX.Model MoECombine.NativeMemory
noncomputable section

/-- Checked views for all nine persistent arena buffers and the original
per-launch parameter storage. No output data or Oracle answer is supplied. -/
def checkedMemory (p : Params) : Except String MemoryEnvironment :=
  p.arena.checkedNativeMemory p.launch 32 (memory p).entryParameters

theorem checked_memory_matches (p : Params) (valid : p.arena.Valid) :
    checkedMemory p = .ok (memory p) := by
  have layout : Source.nativeAllocationLayout (p.arena.nativeLaunchRegions p.launch 32) =
      (memory p).layout := by
    rw [p.arena.native_launch_layout_matches]
    funext address
    cases space : address.space <;> simp only [memory, space]
  have result := p.arena.checked_native_memory_matches valid p.launch 32 (by decide)
    (memory p).entryParameters
  rw [layout] at result
  exact result

def decode (p : Params) (profile : MachineProfile)
    (firstWords secondWords : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32) (other : InitialMemory) : Source.M KernelLaunch := do
  let allocatedMemory ← checkedMemory p
  Source.decodeNativeInputSourceLaunch Kernels.MoECombine.Source.module parameterSymbols {}
    (geometry p) profile allocatedMemory (parameterBase p other) (NativeInput.hostBytes p)
    [inputBuffer p 0 firstWords,inputBuffer p 1 secondWords]

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile) (valid : p.arena.Valid)
    (device : p.launch.device=p.arena.device)
    (firstWords secondWords : Fin (p.arena.n.toNat*p.arena.h.toNat) → BitVec 32)
    (first second : Fin (p.arena.n.toNat*p.arena.h.toNat) → ℚ) (other : InitialMemory)
    (firstDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (firstWords j)=some (first j))
    (secondDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (secondWords j)=some (second j))
    (geometryValid : (geometry p).structuralValidity) (gridZ : p.grid.z=1) (blockZ : p.block.z=1)
    (rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y)
    (columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x)
    (rowNoWrap : p.grid.y*p.block.y≤2^32) (columnNoWrap : p.grid.x*p.block.x≤2^32) :
    ∃ launched : KernelLaunch,
      decode p profile firstWords secondWords other = .ok launched ∧
      Pre p launched.initial (realInput p first) (realInput p second) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p (realInput p first) (realInput p second) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  obtain ⟨launched, decoded, pre, correct, nonvacuous⟩ :=
    NativeMemory.native_correctness_and_nonvacuity p profile valid device firstWords secondWords first second other firstDecoded secondDecoded geometryValid gridZ blockZ rowsCovered columnsCovered rowNoWrap columnNoWrap
  refine ⟨launched, ?_, pre, correct, nonvacuous⟩
  simpa only [decode, checked_memory_matches p valid, bind, Except.bind] using decoded

/-- Independent native Pre instance through the same checked allocation table. -/
theorem pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      decode demoParams profile (fun _ => 0) (fun _ => 0) other = .ok launched ∧
      Pre demoParams launched.initial (fun _ _=>0) (fun _ _=>0) := by
  obtain ⟨launched, decoded, pre⟩ := NativeMemory.native_pre_satisfiable profile other
  have metadata := demo_pre_satisfiable (fun _ _ => 0) (fun _ _ => 0)
  refine ⟨launched, ?_, pre⟩
  simpa only [decode, checked_memory_matches demoParams metadata.arenaValid, bind, Except.bind] using decoded

#print axioms checked_memory_matches
#print axioms correctness_and_nonvacuity
#print axioms pre_satisfiable
end
end MoECombine.NativeAllocation
