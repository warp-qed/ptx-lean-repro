import Frontend.NativeAllocationRules
import Kernels.ScalarMatmul.NativeMemoryProof

namespace ScalarMatmul.NativeAllocation
open PTX.Model
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- The runtime-sized A/B/C views and the original 40-byte parameter
allocation. Actual ABI input occupies 36 bytes; padding is not new input.
Empty buffers remain empty views, including coincident pointers. -/
def regions (p : Params) : List Source.NativeAllocation :=
  [⟨.global p.launch.device, p.a, 4*p.elements .a, 0, 0⟩,
   ⟨.global p.launch.device, p.b, 4*p.elements .b, 1, 0⟩,
   ⟨.global p.launch.device, p.c, 4*p.elements .c, 2, 0⟩,
   ⟨.kernelParam p.launch.device p.launch.grid, 0, 40, 3, 0⟩]

theorem regions_valid (p : Params)
    (noWrap : ∀ buffer, (p.pointer buffer).toNat + 4*p.elements buffer ≤ 2^64)
    (disjoint : ∀ first second, first ≠ second →
      p.elements first = 0 ∨ p.elements second = 0 ∨
      (p.pointer first).toNat + 4*p.elements first ≤ (p.pointer second).toNat ∨
      (p.pointer second).toNat + 4*p.elements second ≤ (p.pointer first).toNat) :
    Source.nativeAllocationsValid (regions p) := by
  have hab := disjoint .a .b (by decide)
  have hac := disjoint .a .c (by decide)
  have hbc := disjoint .b .c (by decide)
  simp only [Params.pointer] at hab hac hbc
  constructor
  · intro region member
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using noWrap .a
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using noWrap .b
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using noWrap .c
    · change 40 ≤ 2^64
      decide
  · intro left leftMember right rightMember
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at leftMember rightMember
    rcases leftMember with rfl | rfl | rfl | rfl <;>
      rcases rightMember with rfl | rfl | rfl | rfl <;>
      simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps] <;> omega

theorem layout_matches (p : Params) :
    Source.nativeAllocationLayout (regions p) = (memory p).layout := by
  funext ⟨space, offset⟩
  cases space with
  | global device =>
      by_cases same : device = p.launch.device <;>
        simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, memory, same]
  | kernelParam device grid =>
      by_cases sameDevice : device = p.launch.device <;>
        by_cases sameGrid : grid = p.launch.grid <;>
        simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains,
          Source.NativeAllocation.physicalAt, memory, sameDevice, sameGrid]
  | constant device => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | shared owner => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | «local» owner => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]
  | functionParam owner frame => simp [Source.nativeAllocationLayout, regions, Source.NativeAllocation.contains, memory]

def checkedMemory (p : Params) : Except String MemoryEnvironment :=
  Source.checkedNativeAllocationMemory (memory p).addressing (memory p).entryParameters (regions p)

theorem checked_memory_matches (p : Params) (conditions : NativeMemory.LayoutConditions p) :
    checkedMemory p = .ok (memory p) := by
  have valid := regions_valid p conditions.noWrap conditions.disjoint
  have fits : ∀ region ∈ regions p, region.fitsWidths (memory p).addressing.widths := by
    intro region member
    have bound := valid.1 region member
    cases space : region.space <;>
      simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth,
        Source.NativeAllocation.withinAddressSpace, AddressWidth.bits, memory, space] using bound
  simp only [checkedMemory, Source.checkedNativeAllocationMemory,
    Source.checkedNativeAllocationLayout, ite_eq_left fits, ite_eq_left valid,
    bind, Except.bind, pure, Except.pure]
  rw [layout_matches]

def decode (p : Params) (profile : MachineProfile)
    (wordsA : Fin (p.elements .a) → BitVec 32) (wordsB : Fin (p.elements .b) → BitVec 32)
    (other : InitialMemory) : Source.M KernelLaunch := do
  let allocatedMemory ← checkedMemory p
  Source.decodeNativeInputSourceLaunch Kernels.ScalarMatmul.Source.module parameterSymbols {}
    (geometry p) profile allocatedMemory (NativeMemory.parameterBase p other) (NativeInput.hostBytes p)
    [NativeMemory.inputBuffer p .a wordsA, NativeMemory.inputBuffer p .b wordsB]

/-- The original empty-buffer exceptions are retained through the actual
checked table and native-byte entry. No positive dimension is added. -/
theorem correctness_and_nonvacuity (p : Params) (conditions : NativeMemory.LayoutConditions p)
    (profile : MachineProfile)
    (wordsA : Fin (p.elements .a) → BitVec 32) (a : Fin (p.elements .a) → ℚ)
    (wordsB : Fin (p.elements .b) → BitVec 32) (b : Fin (p.elements .b) → ℚ)
    (other : InitialMemory)
    (decodedA : ∀ i, NativeFloatInput.decodeFinite .f32 (wordsA i) = some (a i))
    (decodedB : ∀ i, NativeFloatInput.decodeFinite .f32 (wordsB i) = some (b i)) :
    ∃ launched : KernelLaunch, decode p profile wordsA wordsB other = .ok launched ∧
      Pre p launched.initial (NativeMatrix.realMatrix p.m.toNat p.k.toNat a)
        (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete →
        Post p (NativeMatrix.realMatrix p.m.toNat p.k.toNat a)
          (NativeMatrix.realMatrix p.k.toNat p.n.toNat b) e.observe) ∧
      (∃ e : ObservedExecution launched, Consistent e ∧ e.execution.Complete) := by
  obtain ⟨launched, decoded, pre, correct, nonvacuous⟩ :=
    NativeMemory.native_correctness_and_nonvacuity p conditions profile wordsA a wordsB b other decodedA decodedB
  refine ⟨launched, ?_, pre, correct, nonvacuous⟩
  simpa only [decode, checked_memory_matches p conditions, bind, Except.bind] using decoded

/-- For every original layout, actual zero input words give a source launch
and original Pre without invoking correctness or nonvacuity. -/
theorem zero_pre_instance (p : Params) (conditions : NativeMemory.LayoutConditions p)
    (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch, decode p profile (fun _ => 0) (fun _ => 0) other = .ok launched ∧
      Pre p launched.initial (NativeMatrix.realMatrix p.m.toNat p.k.toNat (fun _ => 0))
        (NativeMatrix.realMatrix p.k.toNat p.n.toNat (fun _ => 0)) := by
  obtain ⟨launched, decoded, pre⟩ := NativeMemory.native_zero_pre_instance p conditions profile other
  refine ⟨launched, ?_, pre⟩
  simpa only [decode, checked_memory_matches p conditions, bind, Except.bind] using decoded

theorem pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch, decode demoParams profile (fun _ => 0) (fun _ => 0) other = .ok launched ∧
      Pre demoParams launched.initial (NativeMatrix.realMatrix demoParams.m.toNat demoParams.k.toNat (fun _ => 0))
        (NativeMatrix.realMatrix demoParams.k.toNat demoParams.n.toNat (fun _ => 0)) := by
  obtain ⟨previous, pre⟩ := ScalarMatmul.pre_satisfiable (fun _ _ => 0) (fun _ _ => 0)
  exact zero_pre_instance demoParams (NativeMemory.LayoutConditions.of_pre pre) profile other

theorem zero_inner_pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch, decode zeroInnerParams profile (fun _ => 0) (fun _ => 0) other = .ok launched ∧
      Pre zeroInnerParams launched.initial
        (NativeMatrix.realMatrix zeroInnerParams.m.toNat zeroInnerParams.k.toNat (fun _ => 0))
        (NativeMatrix.realMatrix zeroInnerParams.k.toNat zeroInnerParams.n.toNat (fun _ => 0)) := by
  obtain ⟨previous, pre⟩ := ScalarMatmul.zero_inner_pre_satisfiable (fun _ _ => 0) (fun _ _ => 0)
  exact zero_pre_instance zeroInnerParams (NativeMemory.LayoutConditions.of_pre pre) profile other

#print axioms regions_valid
#print axioms layout_matches
#print axioms checked_memory_matches
#print axioms correctness_and_nonvacuity
#print axioms zero_pre_instance
#print axioms pre_satisfiable
#print axioms zero_inner_pre_satisfiable
end
end ScalarMatmul.NativeAllocation
