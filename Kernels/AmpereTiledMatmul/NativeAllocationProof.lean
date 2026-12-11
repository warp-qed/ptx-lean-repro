import Kernels.AmpereTiledMatmul.NativeAllocationLayoutProof

namespace AmpereTiledMatmul.NativeAllocation
open PTX.Model
noncomputable section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def decode (p : Params) (profile : MachineProfile)
    (wordsA : Fin (p.elements .a) → BitVec 16) (wordsB : Fin (p.elements .b) → BitVec 16)
    (other : InitialMemory) : Source.M KernelLaunch := do
  let allocatedMemory ← checkedMemory p
  Source.decodeNativeInputSourceLaunch Kernels.AmpereTiledMatmul.Source.module parameterSymbols ⟨some .f16⟩
    (geometry p) profile allocatedMemory (NativeMemory.parameterBase p other) (NativeInput.hostBytes p)
    [NativeMemory.inputBuffer p .a wordsA, NativeMemory.inputBuffer p .b wordsB]

/-- The original empty-buffer exceptions are retained through the actual
checked table and native-byte entry. No positive dimension is added. -/
theorem correctness_and_nonvacuity (p : Params) (conditions : NativeMemory.LayoutConditions p)
    (profile : MachineProfile)
    (wordsA : Fin (p.elements .a) → BitVec 16) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 16) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i, NativeFloatInput.decodeFinite .f16 (wordsA i) = some (a i))
    (decodedB : ∀ i, NativeFloatInput.decodeFinite .f16 (wordsB i) = some (b i)) :
    ∃ launched : KernelLaunch, decode p profile wordsA wordsB other = .ok launched ∧
      Pre p launched.initial (NativeMatrix.realMatrix false p.m.toNat p.k.toNat a)
        (NativeMatrix.realMatrix true p.k.toNat p.n.toNat b) ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete →
        Post p (NativeMatrix.realMatrix false p.m.toNat p.k.toNat a)
          (NativeMatrix.realMatrix true p.k.toNat p.n.toNat b) e.observe) ∧
      (∃ e : ObservedExecution launched, Consistent e ∧ e.execution.Complete) := by
  obtain ⟨launched, decoded, pre, correct, nonvacuous⟩ :=
    NativeMemory.native_correctness_and_nonvacuity p conditions profile wordsA a wordsB b other decodedA decodedB
  refine ⟨launched, ?_, pre, correct, nonvacuous⟩
  simp only [decode, checked_memory_matches p conditions, bind, Except.bind]
  exact decoded

/-- For every original layout, actual zero input words give a source launch
and original Pre without invoking correctness or nonvacuity. -/
theorem zero_pre_instance (p : Params) (conditions : NativeMemory.LayoutConditions p)
    (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch, decode p profile (fun _ => 0) (fun _ => 0) other = .ok launched ∧
      Pre p launched.initial (NativeMatrix.realMatrix false p.m.toNat p.k.toNat (fun _ => 0))
        (NativeMatrix.realMatrix true p.k.toNat p.n.toNat (fun _ => 0)) := by
  obtain ⟨launched, decoded, pre⟩ := NativeMemory.native_zero_pre_instance p conditions profile other
  refine ⟨launched, ?_, pre⟩
  simp only [decode, checked_memory_matches p conditions, bind, Except.bind]
  exact decoded

theorem pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch, decode demoParams profile (fun _ => 0) (fun _ => 0) other = .ok launched ∧
      Pre demoParams launched.initial (NativeMatrix.realMatrix false demoParams.m.toNat demoParams.k.toNat (fun _ => 0))
        (NativeMatrix.realMatrix true demoParams.k.toNat demoParams.n.toNat (fun _ => 0)) := by
  obtain ⟨previous, pre⟩ := AmpereTiledMatmul.pre_satisfiable (fun _ _ => 0) (fun _ _ => 0)
  exact zero_pre_instance demoParams (NativeMemory.LayoutConditions.of_pre pre) profile other

theorem zero_inner_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch, decode zeroInnerParams profile (fun _ => 0) (fun _ => 0) other = .ok launched ∧
      Pre zeroInnerParams launched.initial
        (NativeMatrix.realMatrix false zeroInnerParams.m.toNat zeroInnerParams.k.toNat (fun _ => 0))
        (NativeMatrix.realMatrix true zeroInnerParams.k.toNat zeroInnerParams.n.toNat (fun _ => 0)) := by
  obtain ⟨previous, pre⟩ := AmpereTiledMatmul.zero_inner_pre_satisfiable (fun _ _ => 0) (fun _ _ => 0)
  exact zero_pre_instance zeroInnerParams (NativeMemory.LayoutConditions.of_pre pre) profile other

#print axioms correctness_and_nonvacuity
#print axioms zero_pre_instance
#print axioms pre_satisfiable
#print axioms zero_inner_pre_satisfiable
end
end AmpereTiledMatmul.NativeAllocation
