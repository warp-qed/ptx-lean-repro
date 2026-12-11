import Frontend.NativeAllocationRules
import Kernels.Elementwise.NativeMemoryProof

namespace Elementwise.NativeAllocation
open PTX.Model
noncomputable section
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

/-- Runtime-sized global views and the original ABI parameter allocation.
The zero-length case is retained, including coincident empty-buffer pointers. -/
def regions (p : Params) : List Source.NativeAllocation :=
  [⟨.global p.launch.device, p.x, 4*p.n.toNat, 0, 0⟩,
   ⟨.global p.launch.device, p.y, 4*p.n.toNat, 1, 0⟩,
   ⟨.kernelParam p.launch.device p.launch.grid, 0, 32, 2, 0⟩]

theorem regions_valid (p : Params)
    (noWrap : ∀ buffer, (p.pointer buffer).toNat + 4*p.n.toNat ≤ 2^64)
    (disjoint : p.x.toNat + 4*p.n.toNat ≤ p.y.toNat ∨
      p.y.toNat + 4*p.n.toNat ≤ p.x.toNat) :
    Source.nativeAllocationsValid (regions p) := by
  constructor
  · intro region member
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using noWrap .x
    · simpa [Source.NativeAllocation.withinAddressSpace, Params.pointer] using noWrap .y
    · change 32 ≤ 2^64
      decide
  · intro left leftMember right rightMember
    simp only [regions, List.mem_cons, List.not_mem_nil, or_false] at leftMember rightMember
    rcases leftMember with rfl | rfl | rfl <;>
      rcases rightMember with rfl | rfl | rfl <;>
      simp [Source.NativeAllocation.compatible, Source.NativeAllocation.overlaps] <;>
      omega

theorem layout_matches (p : Params) (initial : InitialMemory) :
    Source.nativeAllocationLayout (regions p) = (memory (initial:=initial) p).layout := by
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

def checkedMemory (p : Params) (initial : InitialMemory) : Except String MemoryEnvironment :=
  Source.checkedNativeAllocationMemory (memory (initial:=initial) p).addressing
    (memory (initial:=initial) p).entryParameters (regions p)

theorem checked_memory_matches (p : Params) (initial : InitialMemory)
    (noWrap : ∀ buffer, (p.pointer buffer).toNat + 4*p.n.toNat ≤ 2^64)
    (disjoint : p.x.toNat + 4*p.n.toNat ≤ p.y.toNat ∨
      p.y.toNat + 4*p.n.toNat ≤ p.x.toNat) :
    checkedMemory p initial = .ok (memory (initial:=initial) p) := by
  have valid := regions_valid p noWrap disjoint
  have same := layout_matches p initial
  have fits : ∀ region ∈ regions p, region.fitsWidths (memory (initial:=initial) p).addressing.widths := by
    intro region member
    have bound := valid.1 region member
    cases space : region.space <;>
      simpa [Source.NativeAllocation.fitsWidths, Source.NativeAllocation.addressWidth,
        Source.NativeAllocation.withinAddressSpace, AddressWidth.bits, memory, space] using bound
  simp only [checkedMemory, Source.checkedNativeAllocationMemory,
    Source.checkedNativeAllocationLayout, ite_eq_left fits, ite_eq_left valid,
    bind, Except.bind, pure, Except.pure]
  rw [same]

def decode (p : Params) (profile : MachineProfile)
    (words : Fin p.n.toNat → BitVec 32) (values : Fin p.n.toNat → ℚ)
    (alphaWord betaWord : BitVec 32) (alpha beta : ℚ) (other : InitialMemory) : Source.M KernelLaunch := do
  let allocatedMemory ← checkedMemory p (NativeMemory.initial p values alpha beta other)
  Source.decodeNativeInputSourceLaunch Kernels.Elementwise.Source.module parameterSymbols {}
    (geometry p) profile allocatedMemory (NativeMemory.parameterBase p alpha beta other)
    (NativeInput.hostBytes p alphaWord betaWord) [NativeMemory.inputBuffer p words]

/-- Actual native-byte entry through checked allocations. All conditions are
the existing input decoding and original launch conditions; N=0 is allowed. -/
theorem correctness_and_nonvacuity (p : Params) (profile : MachineProfile)
    (words : Fin p.n.toNat → BitVec 32) (values : Fin p.n.toNat → ℚ)
    (alphaWord betaWord : BitVec 32) (alpha beta : ℚ) (other : InitialMemory)
    (decoded : ∀ i, NativeFloatInput.decodeFinite .f32 (words i) = some (values i))
    (alphaDecoded : NativeFloatInput.decodeFinite .f32 alphaWord = some alpha)
    (betaDecoded : NativeFloatInput.decodeFinite .f32 betaWord = some beta)
    (valid : (geometry p).structuralValidity)
    (coverage : p.n.toNat ≤ p.grid*p.block) (indexNoWrap : p.grid*p.block ≤ 2^32)
    (aligned : ∀ buffer, (p.pointer buffer).toNat % 4 = 0)
    (noWrap : ∀ buffer, (p.pointer buffer).toNat + 4*p.n.toNat ≤ 2^64)
    (disjoint : p.x.toNat + 4*p.n.toNat ≤ p.y.toNat ∨
      p.y.toNat + 4*p.n.toNat ≤ p.x.toNat) :
    ∃ launched : KernelLaunch,
      decode p profile words values alphaWord betaWord alpha beta other = .ok launched ∧
      Pre p launched.initial (fun i => (values i : ℝ)) (alpha : ℝ) (beta : ℝ) ∧
      (∀ e : ObservedExecution launched, Consistent e → e.execution.Complete →
        Post p (fun i => (values i : ℝ)) (alpha : ℝ) (beta : ℝ) e.observe) ∧
      (∃ e : ObservedExecution launched, Consistent e ∧ e.execution.Complete) := by
  obtain ⟨launched, decodedLaunch, pre, correct, nonvacuous⟩ :=
    NativeMemory.native_correctness_and_nonvacuity p profile words values alphaWord betaWord
      alpha beta other decoded alphaDecoded betaDecoded valid coverage indexNoWrap aligned noWrap disjoint
  refine ⟨launched, ?_, pre, correct, nonvacuous⟩
  simpa only [decode, checked_memory_matches p _ noWrap disjoint, bind, Except.bind] using decodedLaunch

/-- The native Pre has a witness without invoking either final proof. -/
theorem pre_satisfiable (profile : MachineProfile) (other : InitialMemory) :
    ∃ launched : KernelLaunch,
      decode demoParams profile (fun _ => 0) (fun _ => 0) 0 0 0 0 other = .ok launched ∧
      Pre demoParams launched.initial (fun _ => 0) 0 0 := by
  have zero : NativeFloatInput.decodeFinite .f32 (0 : BitVec 32) = some (0 : ℚ) := by
    simp [NativeFloatInput.decodeFinite, NativeFloatInput.encoding, FloatFormat.bytes]
  obtain ⟨old, pre⟩ := Elementwise.pre_satisfiable (fun _ => 0) 0 0
  refine ⟨kernel demoParams profile (NativeMemory.initial demoParams (fun _ => 0) 0 0 other), ?_, ?_⟩
  · simpa only [decode, checked_memory_matches demoParams _ pre.noWrap pre.disjoint,
      bind, Except.bind] using
      NativeMemory.native_source_launch demoParams profile (fun _ => 0) (fun _ => 0)
        0 0 0 0 other (fun _ => zero) zero zero pre.geometry pre.coverage pre.indexNoWrap
        pre.aligned pre.noWrap pre.disjoint
  · simpa [kernel] using NativeMemory.original_pre_from_native_inputs demoParams (fun _ => 0) (fun _ => 0)
      0 0 other (fun _ => zero) pre.geometry pre.coverage pre.indexNoWrap
      pre.aligned pre.noWrap pre.disjoint

#print axioms regions_valid
#print axioms layout_matches
#print axioms checked_memory_matches
#print axioms correctness_and_nonvacuity
#print axioms pre_satisfiable
end
end Elementwise.NativeAllocation
