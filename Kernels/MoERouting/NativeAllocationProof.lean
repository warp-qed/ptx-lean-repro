import Kernels.MoEPipeline.ArenaNativeAllocationRules
import Kernels.MoERouting.NativeCertificate

namespace MoERouting.NativeAllocation
open PTX.Model MoERouting.NativeMemory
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
    (leftWords rightWords : Fin p.n.toNat → BitVec 32) (other : InitialMemory) : Source.M KernelLaunch := do
  let allocatedMemory ← checkedMemory p
  Source.decodeNativeInputSourceLaunch Kernels.MoERouting.Source.module parameterSymbols {}
    (geometry p) profile allocatedMemory (parameterBase p other) (NativeInput.hostBytes p)
    [inputBuffer p .score0 leftWords,inputBuffer p .score1 rightWords]

theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (valid : p.arena.Valid)
    (leftWords rightWords : Fin p.n.toNat → BitVec 32) (left right : Fin p.n.toNat → ℚ)
    (other : InitialMemory)
    (leftDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (leftWords j)=some (left j))
    (rightDecoded : ∀ j,NativeFloatInput.decodeFinite .f32 (rightWords j)=some (right j))
    (geometryValid : (geometry p).structuralValidity)
    (coverage : p.n.toNat≤p.grid*p.block) (indexNoWrap : p.grid*p.block≤2^32) :
    ∃ launched : KernelLaunch,
      decode p profile leftWords rightWords other = .ok launched ∧
      Pre p launched.initial (fun j=>(left j : ℝ)) (fun j=>(right j : ℝ)) ∧
      (∀ e : ObservedExecution launched,Consistent e → e.execution.Complete →
        Post p (fun j=>(left j : ℝ)) (fun j=>(right j : ℝ)) e.observe) ∧
      (∃ e : ObservedExecution launched,Consistent e ∧ e.execution.Complete) := by
  obtain ⟨launched, decoded, pre, correct, nonvacuous⟩ :=
    NativeMemory.native_correctness_and_nonvacuity p profile valid leftWords rightWords left right other leftDecoded rightDecoded geometryValid coverage indexNoWrap
  refine ⟨launched, ?_, pre, correct, nonvacuous⟩
  simpa only [decode, checked_memory_matches p valid, bind, Except.bind] using decoded

/-- Independent native Pre instance through the same checked allocation table. -/
theorem pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      decode demoParams profile (fun _ => 0) (fun _ => 0) other = .ok launched ∧
      Pre demoParams launched.initial (fun _=>0) (fun _=>0) := by
  obtain ⟨launched, decoded, pre⟩ := NativeMemory.native_pre_satisfiable profile other
  have metadata := demo_pre_satisfiable (fun _ => 0) (fun _ => 0)
  refine ⟨launched, ?_, pre⟩
  simpa only [decode, checked_memory_matches demoParams metadata.arenaValid, bind, Except.bind] using decoded

#print axioms checked_memory_matches
#print axioms correctness_and_nonvacuity
#print axioms pre_satisfiable
end
end MoERouting.NativeAllocation
