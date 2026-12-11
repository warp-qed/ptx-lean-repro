import Kernels.MoEPipeline.ArenaNativeAllocationRules
import Kernels.MoEExperts.NativeCertificate

namespace MoEExperts.NativeAllocation
open PTX.Model MoEExperts.NativeMemory
noncomputable section

/-- Checked views for all nine persistent arena buffers and the original
per-launch parameter storage. No output data or Oracle answer is supplied. -/
def checkedMemory (p : Params) : Except String MemoryEnvironment :=
  p.arena.checkedNativeMemory p.launch 64 (memory p).entryParameters

theorem checked_memory_matches (p : Params) (valid : p.arena.Valid) :
    checkedMemory p = .ok (memory p) := by
  have layout : Source.nativeAllocationLayout (p.arena.nativeLaunchRegions p.launch 64) =
      (memory p).layout := by
    rw [p.arena.native_launch_layout_matches]
    funext address
    cases space : address.space <;> simp only [memory, space]
  have result := p.arena.checked_native_memory_matches valid p.launch 64 (by decide)
    (memory p).entryParameters
  rw [layout] at result
  exact result

def decode (p : Params) (profile : MachineProfile)
    (data : Inputs p) (other : InitialMemory) : Source.M KernelLaunch := do
  let allocatedMemory ← checkedMemory p
  Source.decodeNativeInputSourceLaunch Kernels.MoEExperts.Source.module parameterSymbols {}
    (geometry p) profile allocatedMemory (parameterBase p other) (NativeInput.hostBytes p)
    (inputBuffers.map (inputBuffer p data))

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (data : Inputs p) (valid : data.Valid) (arenaValid : p.arena.Valid)
    (device : p.launch.device=p.arena.device) (other : InitialMemory)
    (geometryValid : (geometry p).structuralValidity) (gridZ : p.grid.z=2) (blockZ : p.block.z=1)
    (rowsCovered : p.arena.n.toNat≤p.grid.y*p.block.y)
    (columnsCovered : p.arena.h.toNat≤p.grid.x*p.block.x)
    (rowNoWrap : p.grid.y*p.block.y≤2^32) (columnNoWrap : p.grid.x*p.block.x≤2^32) :
    ∃ launched : KernelLaunch,
      decode p profile data other = .ok launched ∧
      Pre p launched.initial data.routes (realTokens p data) (realWeights p data) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p data.routes (realTokens p data) (realWeights p data) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  obtain ⟨launched, decoded, pre, correct, nonvacuous⟩ :=
    NativeMemory.native_correctness_and_nonvacuity p profile data valid arenaValid device other geometryValid gridZ blockZ rowsCovered columnsCovered rowNoWrap columnNoWrap
  refine ⟨launched, ?_, pre, correct, nonvacuous⟩
  simpa only [decode, checked_memory_matches p arenaValid, bind, Except.bind] using decoded

/-- Independent native Pre instance through the same checked allocation table. -/
theorem pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      decode demoParams profile (zeroInputs demoParams) other = .ok launched ∧ Pre demoParams launched.initial (fun _=>0) (fun _ _=>0) (fun _ _ _=>0) := by
  obtain ⟨launched, decoded, pre⟩ := NativeMemory.native_pre_satisfiable profile other
  have metadata := demo_pre_satisfiable (fun _ => 0) (fun _ _ => 0) (fun _ _ _ => 0)
  refine ⟨launched, ?_, pre⟩
  simpa only [decode, checked_memory_matches demoParams metadata.arenaValid, bind, Except.bind] using decoded

#print axioms checked_memory_matches
#print axioms correctness_and_nonvacuity
#print axioms pre_satisfiable
end
end MoEExperts.NativeAllocation
